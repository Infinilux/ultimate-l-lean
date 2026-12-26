import UltimateL_WoodinGHHullStep

/-! Iterate the countable witness step by DC and take the union. An internal
finite tuple in that union is already a tuple over one stage. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative

variable {S κ B C T F X Y a b w : M.Domain}
local_alias "P₀" => ZF.models_kpi_l Z

open Pmax
variable {D E H R U V L G P Q Y' o p q t f g h i j k l s u v x y z F' μ : M.Domain}

variable {A Z' c d n m N W r α θ : M.Domain} (hw : M.IsOmega w) (dc : Dc_d J w)

include hw dc in
set_option maxHeartbeats 2500000 in
theorem gh_hull_chain (c : M.Domain) (ux : M.mem u X)
    (codes : Scode_d J w C) (ax : M.MemberSubset A X) (small : M.CardinalLessOrEqual J A w) :
    ∃ N, M.MemberSubset A N ∧ M.MemberSubset N X ∧ M.CardinalLessOrEqual J N w ∧
      Ssk_closed_d J w c X u C N := by
  obtainₛ P,pool := ⟪D ∈ 𝒫(X) | Formula.satisfies_cardinalLessOrEqual_iff(D,w)⟫ using J
  obtainₛ G,_rel,read := ⟪D,B ∈ P | GhHullStep(w,c,X,u,C,D,B)⟫ using J
  have serial D (dp : M.mem D P) : ∃ B, M.mem B P ∧ M.PairMember J D B G := by
    obtain ⟨dx,ds⟩ := (pool D).mp dp
    obtain ⟨B,bx,bs,h⟩ := gh_hull_step Z hw dc c ux codes dx ds
    have bp := (pool B).mpr ⟨bx,bs⟩
    exact ⟨B,bp,(read D B).mpr ⟨dp,bp,h⟩⟩
  obtain ⟨Q,fn,zero,step⟩ := dc P G A ((pool A).mpr ⟨ax,small⟩) serial
  obtainₛ N,cut := ⟪x ∈ X | ∃ i B, rd_entry0_sat_l(i,B,Q) ∧ x ∈ B⟫
  have un : Cc_union_d J Q N := by
    intro x
    refine ⟨fun h => ((cut x).mp h).2,?_⟩
    rintro ⟨i,B,ib,xb⟩
    exact (cut x).mpr ⟨((pool B).mp (fn.output_mem_of_pairMember ib)).1 x xb,i,B,ib,xb⟩
  have inc := ZF.cc_increasing_of_successor_l J Z hw fn
    (fun i j D B s a b => ((read D B).mp (step i j D B s a b)).2.2.1)
  obtain ⟨o,empty,_⟩ := hw.1.1
  refine ⟨N,fun x xa => (un x).mpr ⟨o,A,zero o empty,xa⟩,fun x h => ((cut x).mp h).1,
    gh_hull_union_countable Z hw dc fn (fun D dp => ((pool D).mp dp).2) un,?_⟩
  intro a i n s ac iw nw sf ex
  obtain ⟨j,D,jd,sd⟩ := ZF.cc_fseq_bound_l J Z hw fn inc un nw sf
  obtain ⟨k,suc,kw⟩ := hw.1.2 j (fn.input_mem_of_pairMember jd)
  obtain ⟨B,_,kb⟩ := fn.2.2 k kw
  have grow := ((read D B).mp (step j k D B suc jd kb)).2.2
  obtain ⟨x,xb,h⟩ := grow.2 a ac i iw n nw s (fn0_of_function_l K sd) ex
  exact ⟨x,(un x).mpr ⟨k,B,kb,xb⟩,h⟩

include hw dc in
theorem gh_countable_elementary (model : Smdl_d J c X R)
    (ne : ∃ u, M.mem u A) (ax : M.MemberSubset A X) (small : M.CardinalLessOrEqual J A w) :
    ∃ N d S, Ssub_d J c d X R N S ∧ M.MemberSubset A N ∧
      M.CardinalLessOrEqual J N w ∧ Selem_d J w c d := by
  obtain ⟨u,ua⟩ := ne
  obtain ⟨C,codes⟩ := scode_exists_l J Z hw
  obtain ⟨N,an,nx,ns,closed⟩ := gh_hull_chain Z hw dc c (ax u ua) codes ax small
  obtain ⟨d,S,sub,elem⟩ := selem_of_skolem_l J Z hw model codes nx (an u ua) closed
  exact ⟨N,d,S,sub,an,ns,elem⟩

#print axioms gh_hull_chain
#print axioms gh_countable_elementary
end UltimateL.Intro.RankMarker
