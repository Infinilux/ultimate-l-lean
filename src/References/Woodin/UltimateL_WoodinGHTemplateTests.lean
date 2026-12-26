import UltimateL_WoodinGHDeltaTests

/-! The real-template recursion, with a varying predicate for each input. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Intro.WeakCollapse
variable {w R θ P I D X F p T A E : M.Domain}
  (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
  (pt : M.mem P θ) (index : Fseq_space_d J w w I)

variable (ox : Od_d X) (cover : GhPoolCover Z R X)
    {q H U L J₀ : M.Domain} {test : M.Domain → M.Domain → Prop}

variable {C : M.Domain} {f g t : M.Domain → M.Domain}
    (bot : GhComputes Z w θ I X (fun _ _ => False))

open InnerModel.Relative
variable {p' q' : M.Domain → M.Domain} (coords : GhCoordinates (M := M) w p' q')
    (range : GhDigitRange (M := M) w C) (labels : GhLabels (M := M) w C t)
    {Y : M.Domain → M.Domain}
    (input : GhComputes Z w θ I X (fun F x => M.mem x (Y F)))

include real ad dc th index ox cover input in
theorem gh_compute_holds (a : GhRealName (M := M) w f) :
    GhComputes Z w θ I X (fun F x => M.mem (f x) (Y F)) := by
  obtain ⟨G,og,r⟩ := a.1
  have op := gh_closed_ex Z real ad dc th index ox cover og (fun x y xf _ => r x xf y)
    (gh_graph_closed Z real.1 a.2.1) input
  apply gh_compute_congr Z op
  intro F _ x xf
  exact ⟨fun ⟨_,_,e,h⟩ => e ▸ h,fun h => ⟨_,a.2.2 x xf,rfl,h⟩⟩

def GhVariables (w : M.Domain) {n} (v : M.Domain → Fin n → M.Domain) : Prop :=
  ∀ i, GhRealName (M := M) w (fun x => v x i)

include real coords in
theorem gh_variables_push {n} {v : M.Domain → Fin n → M.Domain}
    (names : GhVariables (M := M) w v) :
    GhVariables (M := M) w (fun z => Fin.cases (q' z) (v (p' z))) := by
  intro i
  cases i using Fin.cases with
  | zero => exact coords.2.1
  | succ i => exact gh_real_comp Z real (names i) coords.1

include real ad dc th index ox cover input coords range labels in
set_option maxHeartbeats 1600000 in
theorem gh_template_tests {n} (φ : Rt_form_m n) (v : M.Domain → Fin n → M.Domain)
    (names : GhVariables (M := M) w v) :
    GhComputes Z w θ I X (fun F x => Rt_truth_d (Y F) R φ (v x)) := by
  have empty := gh_false_test Z real ad dc th index ox cover input
  induction φ with
  | falsum => exact empty
  | equal i j =>
    exact gh_compute_equal Z real ad dc th index ox cover empty
      (gh_name_real range (names i)) (gh_name_real range (names j))
  | member i j =>
    exact gh_compute_member Z real ad dc th index ox cover empty labels
      (gh_name_real range (names i)) (gh_name_real range (names j))
  | holds i => exact gh_compute_holds Z real ad dc th index ox cover input (names i)
  | @bounded m ψ cl d =>
    let ρ : M.Domain → Env M m := fun x => ⟨v x,fun _ => R⟩
    have env : GhNameEnv (M := M) w C ρ := fun i => gh_name_real range (names i)
    apply gh_compute_congr Z (gh_delta_tests Z real ad dc th index ox cover empty coords labels d cl ρ env)
    intro F _ x _
    exact Formula.closed_env_l ψ cl (ρ := ρ x) (η := ⟨v x,fun _ => Y F⟩) rfl
  | neg _ ih => exact gh_negate Z real ad dc th index ox cover (ih v names)
  | conj _ _ ih jh => exact gh_compute_and Z real ad dc th index ox cover (ih v names) (jh v names)
  | existsR ψ ih =>
    exact gh_real_ex Z real ad dc th index ox cover coords
      (body := fun F x a => Rt_truth_d (Y F) R ψ (Fin.cases a (v x)))
      (ih _ (gh_variables_push Z real coords names))
  | forallR ψ ih =>
    exact gh_real_all Z real ad dc th index ox cover coords
      (body := fun F x a => Rt_truth_d (Y F) R ψ (Fin.cases a (v x)))
      (ih _ (gh_variables_push Z real coords names))

#print axioms gh_compute_holds
#print axioms gh_variables_push
#print axioms gh_template_tests
end UltimateL.Intro.RankMarker
