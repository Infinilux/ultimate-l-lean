import UltimateL_WoodinGHUnionCofinalLaw
import UltimateL_WoodinGHMartinComparisonRank
import UltimateL_WoodinGHPointEdges

/-! Real codes for a whole family of ordinal comparisons, with a uniform test for an infinite descent. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax
variable {w R X Y T L V A B C D E F G H P Q S a b c d e f g h i j k l m n o p q r s t u v x y z
  a' b' c' x' y' u' v' z' : M.Domain}
variable (hw : M.IsOmega w) (real : Baire_d J w R) (idx : Kc_index_d J w f g)

variable {U W I Ω θ : M.Domain}

variable (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
variable (un : GhSCSUniverse Z w R f g U)

variable {κ δ η ν ξ α β γ ε : M.Domain}

variable {N O ρ σ τ V' T' P' L' i' j' : M.Domain}

set_predicate GhUnionOrder / ghUnionOrder_m (w R P c x y) in M using Z :=
  ⟪∃ u ∈ R, GhSplit(w,u,x,y) ∧ rd_entry0_sat_l(c,u,P)⟫

set_predicate GhUnionRanking / ghUnionRanking_m (w R P c η F) in M using Z, Z.1, J :=
  ⟪Formula.satisfies_isOrdinal_iff(η) ∧ Formula.satisfies_isFunctionFromTo_iff(F,R,η) ∧
    (∀ i ∈ η, ∃ x ∈ R, rd_entry0_sat_l(x,i,F)) ∧
    ∀ x ∈ R, ∀ y ∈ R, GhUnionOrder(w,R,P,c,x,y) ↔ GhRankLt(η,F,x,y)⟫

set_predicate GhUnionPath / ghUnionPath_m (w R N P c s) in M using Z, Z.1 :=
  ⟪∀ i ∈ w, ∃ j ∈ w, Formula.satisfies_isSuccessor_iff(j,i) ∧
    ∃ u ∈ R, ∃ v ∈ R, GhUnpack(w,N,s,j,u) ∧ GhUnpack(w,N,s,i,v) ∧ GhUnionOrder(w,R,P,c,u,v)⟫

set_predicate GhUnionOrderValid / ghUnionOrderValid_m (w R N P c) in M using Z, Z.1 :=
  ⟪(∀ x ∈ R, ∀ y ∈ R, GhUnionOrder(w,R,P,c,x,y) → ¬ GhUnionOrder(w,R,P,c,y,x)) ∧
    (∀ x ∈ R, ∀ y ∈ R, ∀ z ∈ R, GhUnionOrder(w,R,P,c,x,z) →
      (GhUnionOrder(w,R,P,c,x,y) ∨ GhUnionOrder(w,R,P,c,y,z))) ∧
    ¬ ∃ s ∈ R, GhUnionPath(w,R,N,P,c,s)⟫

include real ad dc th in
theorem gh_union_order_test (ep : GhBinaryTest Z w R θ (fun a b => Rd_entry_d a b P)) :
    GhUnionTriple Z w R θ (GhUnionOrder Z w R P) := by
  obtain ⟨l,r,co,spl⟩ := gh_coordinates_split Z real
  intro a b c na nb nc
  unfold GhUnionOrder
  apply gh_pc_ex Z real ad dc th co
  have pc := gh_pc_split Z real ad dc th co spl (gh_pc_unconditional_top Z real ad dc th)
    co.2.1 (gh_real_comp Z real nb co.1) (gh_real_comp Z real nc co.1)
  exact gh_pc_and Z real ad dc th pc (ep (gh_real_comp Z real na co.1) co.2.1)

variable (np : Npair_d J w N) (cmp : GhUnionTriple Z w R θ (GhUnionOrder Z w R P))

include real ad dc th np cmp in
set_option maxHeartbeats 2500000 in
theorem gh_union_order_path_pc : GhBinaryTest Z w R θ (GhUnionPath Z w R N P) := by
  obtain ⟨l,r,co⟩ := gh_coordinates Z real
  obtain ⟨z,_,zw⟩ := real.1.1.1
  obtain ⟨head,out⟩ := gh_digit_read zw
  have top := gh_pc_unconditional_top Z real ad dc th
  intro a b na nb
  unfold GhUnionPath
  apply gh_pc_all_nat Z real ad dc th zw co out
  apply gh_pc_exists_nat Z real ad dc th zw co out
  have ci := gh_real_comp Z real co.2.1 co.1
  apply gh_pc_and Z real ad dc th (gh_pc_successor Z real ad dc th zw top out co.2.1 ci)
  apply gh_pc_ex Z real ad dc th co
  apply gh_pc_ex Z real ad dc th co
  have ll := gh_real_comp Z real co.1 co.1
  have ll' := gh_real_comp Z real ll ll
  have u := gh_real_comp Z real co.2.1 co.1
  have s := gh_real_comp Z real nb ll'
  have first := gh_pc_lookup Z real ad dc th np zw top out s (gh_real_comp Z real co.2.1 ll) u
  have second := gh_pc_lookup Z real ad dc th np zw top out s (gh_real_comp Z real ci ll) co.2.1
  exact gh_pc_and Z real ad dc th first (gh_pc_and Z real ad dc th second
    (cmp (gh_real_comp Z real na ll') u co.2.1))

include real ad dc th np cmp in
theorem gh_union_order_valid_pc {a} (na : GhRealName (M:=M) w a) :
    GhPointclass Z w R θ (fun x => GhUnionOrderValid Z w R N P (a x)) := by
  obtain ⟨l,r,co⟩ := gh_coordinates Z real
  have aa := gh_real_comp Z real (gh_real_comp Z real na co.1) co.1
  have xx := gh_real_comp Z real co.2.1 co.1
  unfold GhUnionOrderValid
  apply gh_pc_and Z real ad dc th
  · apply gh_pc_all Z real ad dc th co
    apply gh_pc_all Z real ad dc th co
    exact gh_pc_imp Z real ad dc th (cmp aa xx co.2.1) (gh_pc_not Z real ad dc th (cmp aa co.2.1 xx))
  apply gh_pc_and Z real ad dc th
  · apply gh_pc_all Z real ad dc th co
    apply gh_pc_all Z real ad dc th co
    apply gh_pc_all Z real ad dc th co
    have aaa := gh_real_comp Z real aa co.1
    have xxx := gh_real_comp Z real xx co.1
    exact gh_pc_imp Z real ad dc th (cmp aaa xxx co.2.1)
      (gh_pc_or Z real ad dc th (cmp aaa xxx xx) (cmp aaa xx co.2.1))
  apply gh_pc_not Z real ad dc th
  apply gh_pc_ex Z real ad dc th co
  exact gh_union_order_path_pc Z real ad dc th np @cmp (gh_real_comp Z real na co.1) co.2.1

#print axioms gh_union_order_test
#print axioms gh_union_order_path_pc
#print axioms gh_union_order_valid_pc
end UltimateL.Intro.RankMarker
