import UltimateL_WoodinGHHullChain
import UltimateL_WoodinGHLegalStep

/-! A countable simultaneous closure argument for the join of strong codes.
One rule may have many possible replies.  Only the queries already in the
current countable stage receive a choice of reply.  All quantifiers (also
those over finite histories) are internal to the same ZF model. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


variable {w X D R u A B : M.Domain}

/-- Hit every nonempty row on a countable query set with a countable set. -/
private theorem gh_st_blend_answers (hw : M.IsOmega w) (dc : Dc_d J w)
    (ux : M.mem u X) (small : M.CardinalLessOrEqual J D w) (R : M.Domain) :
    ∃ N, M.MemberSubset N X ∧ M.CardinalLessOrEqual J N w ∧
      ∀ p, M.mem p D → (∃ x, M.mem x X ∧ Rd_entry_d p x R) →
        ∃ x, M.mem x N ∧ Rd_entry_d p x R := by
  obtain ⟨L,lf,inj⟩ := small
  obtainₛ W,un := ⟪w ∪ X⟫
  obtainₛ G,_rel,read := ⟪i,x ∈ W | ∀ p ∈ D, rd_entry0_sat_l(p,i,L) →
    (∃ y ∈ X, rd_entry0_sat_l(p,y,R)) → rd_entry0_sat_l(p,x,R)⟫ using J
  have hits i (iw : M.mem i w) : ∃ x, M.mem x X ∧ Rd_entry_d i x G := by
    by_cases ex : ∃ p, M.mem p D ∧ Rd_entry_d p i L ∧ ∃ y, M.mem y X ∧ Rd_entry_d p y R
    · obtain ⟨p,_,pi,x,xx,ans⟩ := ex
      refine ⟨x,xx,(read i x).mpr ⟨(un i).mpr (.inl iw),(un x).mpr (.inr xx),?_⟩⟩
      intro q _ qi _
      exact inj p q i pi qi ▸ ans
    exact ⟨u,ux,(read i u).mpr ⟨(un i).mpr (.inl iw),(un u).mpr (.inr ux),
      fun p pd pi hit => (ex ⟨p,pd,pi,hit⟩).elim⟩⟩
  obtain ⟨F,ff,law⟩ := dc_uniformize_l Z hw dc hits
  have fn := fn0_function_l K ff
  obtainₛ N,ran := ⟪ranₛ(F)⟫ via fn
  refine ⟨N,?_,gh_hull_range Z hw ff ran,?_⟩
  · intro x xn
    obtain ⟨_,ix⟩ := (ran x).mp xn
    exact (ff.bound_l ix).2
  intro p pd hit
  obtain ⟨i,iw,pi⟩ := lf.2.2 p pd
  obtain ⟨x,_,ix⟩ := ff.2.1 i iw
  exact ⟨x,(ran x).mpr ⟨i,ix⟩,((read i x).mp (law i x ix)).2.2 p pd pi hit⟩

set_predicate GhSTBlendStep / ghSTBlendStep_m (w X R A B) in M :=
  ⟪A ⊆ B ∧ ∀ a ∈ A, ∀ n ∈ w, ∀ s p, Fn0_d(n,A,s) → kpair0_sat_l(p,a,s) →
    (∃ x ∈ X, rd_entry0_sat_l(p,x,R)) → ∃ x ∈ B, rd_entry0_sat_l(p,x,R)⟫

private theorem gh_st_blend_grow (hw : M.IsOmega w) (dc : Dc_d J w)
    (ux : M.mem u X) (ax : M.MemberSubset A X) (small : M.CardinalLessOrEqual J A w)
    (R : M.Domain) : ∃ B, M.MemberSubset B X ∧ M.CardinalLessOrEqual J B w ∧
      GhSTBlendStep (M:=M) w X R A B := by
  obtain ⟨S,space,ss⟩ := ZF.fseq_countable_space_l J Z hw small
  obtainₛ D,prod := ⟪A × S⟫ using J
  obtain ⟨N,nx,ns,ans⟩ := gh_st_blend_answers Z hw dc ux
    (ZF.countable_product_l J Z hw small ss prod) R
  obtainₛ B,join := ⟪A ∪ N⟫
  refine ⟨B,fun x xb => ((join x).mp xb).elim (ax x) (nx x),
    ZF.countable_union_two_l J Z hw small ns join,fun x xa => (join x).mpr (.inl xa),?_⟩
  intro a aa n nw s p sf tag hit
  obtain ⟨x,xn,h⟩ := ans p ((prod p).mpr
    ⟨a,aa,s,(space s).mpr ⟨n,nw,fn0_function_l K sf⟩,tag⟩) hit
  exact ⟨x,(join x).mpr (.inr xn),h⟩

set_option maxHeartbeats 1900000 in
theorem gh_st_blend_closure (hw : M.IsOmega w) (dc : Dc_d J w)
    (ux : M.mem u X) (R : M.Domain) :
    ∃ N, M.mem u N ∧ M.MemberSubset N X ∧ M.CardinalLessOrEqual J N w ∧
      GhSTBlendStep (M:=M) w X R N N := by
  obtainₛ A,one := ⟪{u}⟫
  obtain ⟨o,empty,ow⟩ := hw.1.1
  obtain ⟨f,ff,_⟩ := ZF.exists_constantFunction Z J (source:=A) ow
  have small : M.CardinalLessOrEqual J A w := ⟨f,ff,fun x y _ ex ey =>
    ((one x).mp (ff.input_mem_of_pairMember ex)).trans ((one y).mp (ff.input_mem_of_pairMember ey)).symm⟩
  obtainₛ P,pool := ⟪D ∈ 𝒫(X) | Formula.satisfies_cardinalLessOrEqual_iff(D,w)⟫ using J
  obtainₛ G,_rel,read := ⟪D,B ∈ P | GhSTBlendStep(w,X,R,D,B)⟫ using J
  have serial D (dp : M.mem D P) : ∃ B, M.mem B P ∧ M.PairMember J D B G := by
    obtain ⟨dx,ds⟩ := (pool D).mp dp
    obtain ⟨B,bx,bs,h⟩ := gh_st_blend_grow Z hw dc ux dx ds R
    have bp := (pool B).mpr ⟨bx,bs⟩
    exact ⟨B,bp,(read D B).mpr ⟨dp,bp,h⟩⟩
  obtain ⟨Q,fn,zero,step⟩ := dc P G A
    ((pool A).mpr ⟨fun x xa => ((one x).mp xa).symm ▸ ux,small⟩) serial
  obtainₛ N,cut := ⟪x ∈ X | ∃ i B, rd_entry0_sat_l(i,B,Q) ∧ x ∈ B⟫
  have un : Cc_union_d J Q N := by
    intro x
    refine ⟨fun h => ((cut x).mp h).2,?_⟩
    rintro ⟨i,B,ib,xb⟩
    exact (cut x).mpr ⟨((pool B).mp (fn.output_mem_of_pairMember ib)).1 x xb,i,B,ib,xb⟩
  have inc := ZF.cc_increasing_of_successor_l J Z hw fn
    (fun i j D B s a b => ((read D B).mp (step i j D B s a b)).2.2.1)
  refine ⟨N,(un u).mpr ⟨o,A,zero o empty,(one u).mpr rfl⟩,fun x h => ((cut x).mp h).1,
    gh_hull_union_countable Z hw dc fn (fun D dp => ((pool D).mp dp).2) un,fun _ => id,?_⟩
  intro a an n nw s p sf tag hit
  obtain ⟨i,C,ic,ac⟩ := (un a).mp an
  obtain ⟨j,D,jd,sd⟩ := ZF.cc_fseq_bound_l J Z hw fn inc un nw (fn0_function_l K sf)
  obtain ⟨l,lw,il,jl⟩ := gh_later Z hw (fn.input_mem_of_pairMember ic) (fn.input_mem_of_pairMember jd)
  obtain ⟨L,_,ll⟩ := fn.2.2 l lw
  obtain ⟨k,suc,kw⟩ := hw.1.2 l lw
  obtain ⟨B,_,kb⟩ := fn.2.2 k kw
  have sl : M.IsSetFunctionFromTo J s n L := by
    refine ⟨sd.1,sd.2.1,?_⟩
    intro e en
    obtain ⟨v,vd,ev⟩ := sd.2.2 e en
    exact ⟨v,inc j l D L jl jd ll v vd,ev⟩
  have grow := ((read L B).mp (step l k L B suc ll kb)).2.2
  obtain ⟨x,xb,h⟩ := grow.2 a (inc i l C L il ic ll a ac) n nw s p (fn0_of_function_l K sl) tag hit
  exact ⟨x,(un x).mpr ⟨k,B,kb,xb⟩,h⟩

#print axioms gh_st_blend_closure
end UltimateL.Intro.RankMarker
