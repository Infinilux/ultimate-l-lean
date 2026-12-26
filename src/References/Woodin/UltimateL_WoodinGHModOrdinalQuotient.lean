import UltimateL_WoodinGHModOrdinalRank
import YesMetaZFC.Model.SetTheory.ReducedPower.SourceModel
import YesMetaZFC.SetTheory.Ord.OrderType

/-! The actual bounded quotient, as opposed to just the strict
comparison on representatives. The well-foundedness proof uses
the quotient projection but never a choice of all representatives. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

theorem gh_rank_mod_actual_quotient {w D U H κ : M.Domain}
    (hw : M.IsOmega w) (dc : Dc_d J w) (cc : FilterZF.Cc_d w D U)
    (base : FilterZF.Base_d (ℳ:=M) D U)
    (ranks : ∀ f, M.mem f H → Fn0_d D κ f) (hne : ∃ f, M.mem f H) :
    ∃ p Q T, Rp_map_d J D κ U H p Q ∧ M.IsSetRelation J T ∧ Wf_rel_d Q T ∧
      (∀ f g a b, Rd_entry_d f a p → Rd_entry_d g b p →
        (Rd_entry_d a b T ↔ GhRankModLt (M:=M) D U f g)) := by
  obtain ⟨R,_,rr⟩ := wf_membership_l Z κ
  obtain ⟨c,p,Q,T,mod⟩ := rp_model_exists_l J Z base ranks hne R
  have compare f g a b (fa : Rd_entry_d f a p) (gb : Rd_entry_d g b p) :
      Rd_entry_d a b T ↔ GhRankModLt (M:=M) D U f g := by
    have ff := ranks f (mod.map.projection.input_mem_of_pairMember fa)
    have gf := ranks g (mod.map.projection.input_mem_of_pairMember gb)
    refine (mod.relation f g a b fa gb).trans ⟨?_,?_⟩
    · rintro ⟨A,au,rd⟩
      refine ⟨A,au,fun d da => ?_⟩
      obtain ⟨x,_,y,_,dx,dy,xy⟩ := rd d da
      exact ⟨base.bounds A au d da,x,y,dx,dy,((rr x y).mp xy).2.2⟩
    · rintro ⟨A,au,rd⟩
      refine ⟨A,au,fun d da => ?_⟩
      obtain ⟨_,x,y,dx,dy,xy⟩ := rd d da
      have xk := (ff.bound_l dx).2
      have yk := (gf.bound_l dy).2
      exact ⟨x,xk,y,yk,dx,dy,(rr x y).mpr ⟨xk,yk,xy⟩⟩
  obtain ⟨P,_,wf,spec⟩ := gh_rank_mod_relation Z hw dc cc ranks
  have pi := fn0_of_function_l K mod.map.projection
  have onto a (aq : M.mem a Q) : ∃ f, Rd_entry_d f a p := (mod.map.range a).mp aq
  have wq : Wf_rel_d Q T := (wf_quotient_l Z pi onto (by
    intro f g a b fa gb
    exact (compare f g a b fa gb).trans ⟨fun h => (spec f g).mpr
      ⟨(pi.bound_l fa).1,(pi.bound_l gb).1,h⟩,fun h => ((spec f g).mp h).2.2⟩)).mpr wf
  exact ⟨p,Q,T,mod.map,mod.code.2.2.1,wq,compare⟩

include Z in
private theorem s_mod_trichotomy {D U κ f g : M.Domain} (ord : M.IsOrdinal κ)
    (ultra : FilterZF.Maximal_d (ℳ:=M) D U) (ff : Fn0_d D κ f) (gf : Fn0_d D κ g) :
    Rp_eq_d κ U f g ∨ GhRankModLt (M:=M) D U f g ∨ GhRankModLt (M:=M) D U g f := by
  obtainₛ P,pow := ⟪𝒫(D)⟫
  obtainₛ A,ar := ⟪d ∈ D | ∃ x ∈ κ, rd_entry0_sat_l(d,x,f) ∧ rd_entry0_sat_l(d,x,g)⟫
  obtainₛ B,br := ⟪d ∈ D | d ∉ A⟫
  rcases FilterZF.maximal_decides_d K pow ultra (fun d da => ((ar d).mp da).1) br with au|bu
  · exact .inl ⟨A,au,fun d da => ((ar d).mp da).2⟩
  obtainₛ L,lr := ⟪d ∈ D | GhRankModPoint(D,f,g,d)⟫
  obtainₛ C,cr := ⟪d ∈ D | d ∉ L⟫
  rcases FilterZF.maximal_decides_d K pow ultra (fun d dl => ((lr d).mp dl).1) cr with lu|cu
  · exact .inr (.inl ⟨L,lu,fun d dl => ((lr d).mp dl).2⟩)
  obtain ⟨V,vu,vb,vc⟩ := ultra.1.2.2.2 B C bu cu
  refine .inr (.inr ⟨V,vu,fun d dv => ?_⟩)
  obtain ⟨dd,da⟩ := (br d).mp (vb d dv)
  have dl := ((cr d).mp (vc d dv)).2
  obtain ⟨x,xk,dx⟩ := ff.2.1 d dd
  obtain ⟨y,yk,dy⟩ := gf.2.1 d dd
  rcases KP.ordinal_trichotomy_l K (ord.mem xk) (ord.mem yk) with eq|lt|gt
  · exact (da ((ar d).mpr ⟨dd,x,xk,dx,eq.symm ▸ dy⟩)).elim
  · exact (dl ((lr d).mpr ⟨dd,dd,x,y,dx,dy,lt⟩)).elim
  · exact ⟨dd,y,x,dy,dx,gt⟩

include Z in
private theorem s_mod_trans {D U κ f g h : M.Domain} (ord : M.IsOrdinal κ)
    (base : FilterZF.Base_d (ℳ:=M) D U) (gf : Fn0_d D κ g) (hf : Fn0_d D κ h)
    (fg : GhRankModLt (M:=M) D U f g) (gh : GhRankModLt (M:=M) D U g h) :
    GhRankModLt (M:=M) D U f h := by
  obtain ⟨A,au,ar⟩ := fg
  obtain ⟨B,bu,br⟩ := gh
  obtain ⟨C,cu,ca,cb⟩ := base.meet A B au bu
  refine ⟨C,cu,fun d cd => ?_⟩
  obtain ⟨dd,x,y,dx,dy,xy⟩ := ar d (ca d cd)
  obtain ⟨_,y',z,dy',dz,yz⟩ := br d (cb d cd)
  obtain rfl := (fn0_function_l K gf).1.2 d y y' dy dy'
  exact ⟨dd,x,z,dx,dz,(ord.mem (hf.bound_l dz).2).transitive y yz x xy⟩

/-- On any nonempty actual family of ordinal-valued functions, the
quotient of the strict comparison is an internal well-order, with its
genuine internal ordinal order type. -/
theorem gh_rank_mod_ordinal_type {w D U H κ : M.Domain}
    (hw : M.IsOmega w) (dc : Dc_d J w) (cc : FilterZF.Cc_d w D U)
    (ultra : FilterZF.Maximal_d (ℳ:=M) D U) (ord : M.IsOrdinal κ)
    (ranks : ∀ f, M.mem f H → Fn0_d D κ f) (hne : ∃ f, M.mem f H) :
    ∃ p Q T α, Rp_map_d J D κ U H p Q ∧ M.IsSetCodedWellOrder J T Q ∧ M.IsOrdinal α ∧
      M.IsWellOrderType J T Q α ∧ (∀ f g a b, Rd_entry_d f a p → Rd_entry_d g b p →
        (Rd_entry_d a b T ↔ GhRankModLt (M:=M) D U f g)) := by
  let base := ultra.1.base_l
  obtain ⟨p,Q,T,m,rel,wf,read⟩ := gh_rank_mod_actual_quotient Z hw dc cc base ranks hne
  have repr a (aq : M.mem a Q) : ∃ f, Rd_entry_d f a p := (m.range a).mp aq
  have fn {a f} (fa : Rd_entry_d f a p) := ranks f (m.projection.input_mem_of_pairMember fa)
  have cmp a (aq : M.mem a Q) b (bq : M.mem b Q) :
      M.SameMembers a b ∨ Rd_entry_d a b T ∨ Rd_entry_d b a T := by
    obtain ⟨f,fa⟩ := repr a aq
    obtain ⟨g,gb⟩ := repr b bq
    rcases s_mod_trichotomy Z ord ultra (fn fa) (fn gb) with eq|lt|gt
    · obtain rfl := (rp_kernel_l J Z.1 base m fa gb).mpr eq
      exact .inl (fun _ => Iff.rfl)
    · exact .inr (.inl ((read f g a b fa gb).mpr lt))
    · exact .inr (.inr ((read g f b a gb fa).mpr gt))
  have well : M.IsSetCodedWellOrder J T Q := by
    refine ⟨⟨rel,⟨?_,?_⟩,cmp⟩,?_⟩
    · intro a aq aa
      obtain ⟨f,fa⟩ := repr a aq
      obtain ⟨B,bu,hB⟩ := (read f f a a fa fa).mp aa
      obtain ⟨d,db⟩ := ultra.2.1 B bu
      obtain ⟨_,x,y,dx,dy,lt⟩ := hB d db
      obtain rfl := (fn0_function_l K (fn fa)).1.2 d x y dx dy
      exact KP.mem_irrefl_d K x lt
    · intro a aq b bq c cq ab bc
      obtain ⟨f,fa⟩ := repr a aq
      obtain ⟨g,gb⟩ := repr b bq
      obtain ⟨h,hc⟩ := repr c cq
      exact (read f h a c fa hc).mpr (s_mod_trans Z ord base (fn gb) (fn hc)
        ((read f g a b fa gb).mp ab) ((read g h b c gb hc).mp bc))
    · intro A sub ne
      obtain ⟨a,aa,least⟩ := wf A sub ne
      refine ⟨a,aa,fun b ba => ?_⟩
      rcases cmp a (sub a aa) b (sub b ba) with eq|lt|gt
      · exact .inl eq
      · exact .inr lt
      · exact (least b ba gt).elim
  obtain ⟨α,ty,_⟩ := ZF.wellOrderType_existsUnique Z J well
  exact ⟨p,Q,T,α,m,well,Structure.IsWellOrderType.isOrdinal Z J well ty,ty,read⟩

/-- The address of any representative is given by a single internal
graph: compose the actual projection with the actual order collapse.
Equality of addresses is equality modulo U, not equality of chosen
representatives. -/
theorem gh_rank_mod_addresses {w D U H κ : M.Domain}
    (hw : M.IsOmega w) (dc : Dc_d J w) (cc : FilterZF.Cc_d w D U)
    (ultra : FilterZF.Maximal_d (ℳ:=M) D U) (ord : M.IsOrdinal κ)
    (ranks : ∀ f, M.mem f H → Fn0_d D κ f) (hne : ∃ f, M.mem f H) :
    ∃ α q, M.IsOrdinal α ∧ M.IsSetFunctionFromTo J q H α ∧ M.IsSetSurjectiveOnto J q H α ∧
      (∀ f g a b, Rd_entry_d f a q → Rd_entry_d g b q →
        (a = b ↔ Rp_eq_d κ U f g) ∧ (M.mem a b ↔ GhRankModLt (M:=M) D U f g)) := by
  obtain ⟨p,Q,T,α,m,well,ao,⟨c,cf,ran⟩,cmp⟩ := gh_rank_mod_ordinal_type Z hw dc cc ultra ord ranks hne
  have ff : M.IsSetFunctionFromTo J c Q α := ⟨cf.1,cf.2.1,fun a aq => by
    obtain ⟨i,ai⟩ := (cf.2.1 a).mp aq
    exact ⟨i,(ran i).mpr ⟨a,ai⟩,ai⟩⟩
  have inj : M.IsSetInjective J c := cf.isSetInjective Z J well
  obtainₛ q,qf,read := ⟪c ∘ p⟫ using J via m.projection, ff
  refine ⟨α,q,ao,qf,?_ ,?_⟩
  · intro i ia
    obtain ⟨a,ai⟩ := (ran i).mp ia
    obtain ⟨f,fa⟩ := (m.range a).mp (ff.input_mem_of_pairMember ai)
    have fh := m.projection.input_mem_of_pairMember fa
    exact ⟨f,fh,(read f i).mpr ⟨fh,a,fa,ai⟩⟩
  · intro f g i j fi gj
    obtain ⟨_,a,fa,ai⟩ := (read f i).mp fi
    obtain ⟨_,b,gb,bj⟩ := (read g j).mp gj
    exact ⟨(show i = j ↔ a = b from
      ⟨fun eq => inj a b i ai (eq.symm ▸ bj),fun eq => ff.1.2 a i j ai (eq.symm ▸ bj)⟩).trans
      (rp_kernel_l J Z.1 ultra.1.base_l m fa gb),
      (cf.relation_iff_mem Z J well ai bj).symm.trans (cmp f g a b fa gb)⟩

/-- This is the direct interface to a countable-fibre lemma. With a
large exact fibre at n the representative has the same ordinal address
as the literal constant n, provided both graphs are in the family. -/
theorem gh_rank_mod_equal_of_fibre {D U κ f g n A : M.Domain}
    (nk : M.mem n κ) (au : M.mem A U)
    (hit : ∀ d, M.mem d A → M.mem d D ∧ Rd_entry_d d n f)
    (constant : ∀ d, M.mem d D → Rd_entry_d d n g) :
    Rp_eq_d κ U f g :=
  ⟨A,au,fun d da => ⟨n,nk,(hit d da).2,constant d (hit d da).1⟩⟩

#print axioms gh_rank_mod_actual_quotient
#print axioms gh_rank_mod_ordinal_type
#print axioms gh_rank_mod_addresses
#print axioms gh_rank_mod_equal_of_fibre
end UltimateL.Intro.RankMarker
