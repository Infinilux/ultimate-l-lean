import UltimateL_WoodinGHUnionOrderValid

/-! Run the coding-lemma instructions with a real parameter for the comparison. -/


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

set_predicate GhUnionStep / ghUnionStep_m (w R P L a b t u d p q) in M using Z :=
  ⟪(∃ y ∈ R, GhTagPair(w,R,a,p,y,q)) ∨
    (∃ c ∈ R, GhSplit(w,p,b,c) ∧ ∃ x ∈ R, GhRun(L,c,x,q)) ∨
    (∃ c ∈ R, ∃ x ∈ R, GhTagPair(w,R,t,p,c,x) ∧
      ∃ v ∈ R, GhUnionOrder(w,R,P,d,v,x) ∧ GhCall(w,R,L,t,c,v,q)) ∨
    (∃ c ∈ R, GhSplit(w,p,u,c) ∧ ∃ v ∈ R, GhCall(w,R,L,t,c,v,q))⟫

theorem gh_union_step_go (rank : GhUnionRanking Z w R P d η F) :
    GhUnionStep Z w R P L a b t u d p q ↔ GhGo Z w R η F L a b t u p q := by
  refine or_congr Iff.rfl (or_congr Iff.rfl (or_congr ?_ ?_))
  · refine exists_congr fun c => and_congr_right fun _ => exists_congr fun x =>
      and_congr_right fun xr => and_congr_right fun _ => ?_
    apply Iff.trans _ (gh_instruction_prior_eq Z rank.1).symm
    exact exists_congr fun v => and_congr_right fun vr => and_congr (rank.2.2.2 v vr x xr) Iff.rfl
  exact exists_congr fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    (gh_final_eq Z rank.2.1).symm

variable (cmp : GhUnionTriple Z w R θ (GhUnionOrder Z w R P))
    (ev : GhResponseTest Z w R θ L)

include real ad dc th cmp ev in
set_option maxHeartbeats 3200000 in
theorem gh_union_step_test (a b t u : M.Domain) :
    GhUnionTriple Z w R θ (GhUnionStep Z w R P L a b t u) := by
  obtain ⟨l,r,co,spl⟩ := gh_coordinates_split Z real
  have top := gh_pc_unconditional_top Z real ad dc th
  intro d p q nd np nq
  have ll := gh_real_comp Z real co.1 co.1
  have rl := gh_real_comp Z real co.2.1 co.1
  unfold GhUnionStep
  apply gh_pc_or Z real ad dc th (gh_pc_expand Z real ad dc th co spl top a np nq)
  apply gh_pc_or Z real ad dc th (gh_pc_collect Z real ad dc th co spl top @ev b np nq)
  apply gh_pc_or Z real ad dc th
  · apply gh_pc_ex Z real ad dc th co
    apply gh_pc_ex Z real ad dc th co
    have tag := gh_pc_tag Z real ad dc th co spl top (gh_real_comp Z real np ll) rl co.2.1 t
    apply gh_pc_and Z real ad dc th tag
    apply gh_pc_ex Z real ad dc th co
    have lll := gh_real_comp Z real ll co.1
    have ord := cmp (gh_real_comp Z real nd lll) co.2.1 rl
    exact gh_pc_and Z real ad dc th ord (gh_pc_call Z real ad dc th co spl top @ev
      (gh_real_comp Z real rl co.1) co.2.1 (gh_real_comp Z real nq lll) t)
  apply gh_pc_ex Z real ad dc th co
  have tag := gh_pc_tagged Z real ad dc th co spl top (gh_real_comp Z real np co.1) co.2.1 u
  apply gh_pc_and Z real ad dc th tag
  apply gh_pc_ex Z real ad dc th co
  exact gh_pc_call Z real ad dc th co spl top @ev rl co.2.1 (gh_real_comp Z real nq ll) t

set_predicate GhUnionSelect / ghUnionSelect_m (w R H d p y) in M using Z :=
  ⟪∃ x ∈ R, GhSplit(w,x,d,p) ∧ rd_entry0_sat_l(x,y,H)⟫

include real ad dc th in
theorem gh_union_select_test (pr : GhBinaryTest Z w R θ (fun x y => Rd_entry_d x y H)) :
    GhUnionTriple Z w R θ (GhUnionSelect Z w R H) := by
  obtain ⟨l,r,co,spl⟩ := gh_coordinates_split Z real
  intro d p y nd np ny
  unfold GhUnionSelect
  apply gh_pc_ex Z real ad dc th co
  have pc := gh_pc_split Z real ad dc th co spl (gh_pc_unconditional_top Z real ad dc th)
    co.2.1 (gh_real_comp Z real nd co.1) (gh_real_comp Z real np co.1)
  exact gh_pc_and Z real ad dc th pc (pr co.2.1 (gh_real_comp Z real ny co.1))

#print axioms gh_union_step_go
#print axioms gh_union_step_test
#print axioms gh_union_select_test
end UltimateL.Intro.RankMarker
