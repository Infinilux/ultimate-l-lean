import UltimateL_WoodinGHUnionOrderPairs

/-! A projective test for strict rank comparison across different codes, using a relation closed under predecessor challenges. -/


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

set_predicate GhUnionResponse / ghUnionResponse_m (w R P H d e p x y) in M using Z :=
  ⟪∃ a ∈ R, ∃ b ∈ R, GhUnionLink(w,R,H,d,p,a,b) ∧
    ¬ GhUnionOrder(w,R,P,d,a,x) ∧ GhUnionOrder(w,R,P,e,b,y)⟫

set_predicate GhUnionCompare / ghUnionCompare_m (w R P H d e x y) in M using Z :=
  ⟪∃ p ∈ R, GhUnionResponse(w,R,P,H,d,e,p,x,y) ∧
    ∀ a ∈ R, ∀ b ∈ R, GhUnionLink(w,R,H,d,p,a,b) → GhUnionOrder(w,R,P,e,b,y) →
      ∀ z ∈ R, GhUnionOrder(w,R,P,d,z,a) → GhUnionResponse(w,R,P,H,d,e,p,z,b)⟫

variable (cmp : GhUnionTriple Z w R θ (GhUnionOrder Z w R P)) (pr : GhUnionLinkTest Z w R θ H)

include real ad dc th cmp pr in
set_option maxHeartbeats 2200000 in
theorem gh_union_response_pc {d e p x y} (nd : GhRealName (M:=M) w d)
    (ne : GhRealName (M:=M) w e) (np : GhRealName (M:=M) w p)
    (nx : GhRealName (M:=M) w x) (ny : GhRealName (M:=M) w y) :
    GhPointclass Z w R θ (fun t => GhUnionResponse Z w R P H (d t) (e t) (p t) (x t) (y t)) := by
  obtain ⟨l,r,co⟩ := gh_coordinates Z real
  have ll := gh_real_comp Z real co.1 co.1
  have a := gh_real_comp Z real co.2.1 co.1
  have dd := gh_real_comp Z real nd ll
  have link := pr dd (gh_real_comp Z real np ll) a co.2.1
  have past := cmp dd a (gh_real_comp Z real nx ll)
  have below := cmp (gh_real_comp Z real ne ll) co.2.1 (gh_real_comp Z real ny ll)
  unfold GhUnionResponse
  apply gh_pc_ex Z real ad dc th co
  apply gh_pc_ex Z real ad dc th co
  exact gh_pc_and Z real ad dc th link (gh_pc_and Z real ad dc th (gh_pc_not Z real ad dc th past) below)

include real ad dc th cmp pr in
set_option maxHeartbeats 2900000 in
theorem gh_union_compare_pc {d e x y} (nd : GhRealName (M:=M) w d)
    (ne : GhRealName (M:=M) w e) (nx : GhRealName (M:=M) w x) (ny : GhRealName (M:=M) w y) :
    GhPointclass Z w R θ (fun t => GhUnionCompare Z w R P H (d t) (e t) (x t) (y t)) := by
  obtain ⟨l,r,co⟩ := gh_coordinates Z real
  have ll := gh_real_comp Z real co.1 co.1
  have lll := gh_real_comp Z real ll co.1
  have p := gh_real_comp Z real co.2.1 ll
  have a := gh_real_comp Z real co.2.1 co.1
  have d' := gh_real_comp Z real nd lll
  have e' := gh_real_comp Z real ne lll
  have init := gh_union_response_pc Z real ad dc th @cmp @pr (gh_real_comp Z real nd co.1)
    (gh_real_comp Z real ne co.1) co.2.1 (gh_real_comp Z real nx co.1) (gh_real_comp Z real ny co.1)
  unfold GhUnionCompare
  apply gh_pc_ex Z real ad dc th co
  apply gh_pc_and Z real ad dc th init
  apply gh_pc_all Z real ad dc th co
  apply gh_pc_all Z real ad dc th co
  apply gh_pc_imp Z real ad dc th (pr d' p a co.2.1)
  apply gh_pc_imp Z real ad dc th (cmp e' co.2.1 (gh_real_comp Z real ny lll))
  apply gh_pc_all Z real ad dc th co
  have d'' := gh_real_comp Z real d' co.1
  have below := cmp d'' co.2.1 (gh_real_comp Z real a co.1)
  have next := gh_union_response_pc Z real ad dc th @cmp @pr d'' (gh_real_comp Z real e' co.1)
    (gh_real_comp Z real p co.1) co.2.1 a
  exact gh_pc_imp Z real ad dc th below next

#print axioms gh_union_response_pc
#print axioms gh_union_compare_pc
end UltimateL.Intro.RankMarker
