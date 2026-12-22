import UltimateL_WoodinGHLogicalTests

/-! Induction over the actual Δ₀ certificates. All values of the
environment are names, including those introduced by bounded quantification. -/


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

variable {p' q' : M.Domain → M.Domain} (coords : GhCoordinates (M := M) w p' q')
    (labels : GhLabels (M := M) w C t)

def GhNameEnv (w C : M.Domain) {n} (ρ : M.Domain → Env M n) : Prop :=
  ∀ i, GhName (M := M) w C (fun x => (ρ x).bound i)

include real coords labels in
theorem gh_name_push {n} {ρ : M.Domain → Env M n} (names : GhNameEnv (M := M) w C ρ) :
    GhNameEnv (M := M) w C (fun z => (ρ (p' z)).push (t (q' z))) := by
  intro i
  cases i using Fin.cases with
  | zero => exact gh_name_comp Z real labels.1 coords.2.1
  | succ i => exact gh_name_comp Z real (names i) coords.1

include real ad dc th index ox cover bot coords labels in
set_option maxHeartbeats 2000000 in
theorem gh_delta_tests {n} {φ : Formula 1 n} (d : φ.IsDelta0) (cl : φ.FreeClosed)
    (ρ : M.Domain → Env M n) (names : GhNameEnv (M := M) w C ρ) :
    GhComputes Z w θ I X (fun _ x => Formula.satisfies (ρ x) φ) := by
  induction d with
  | falsum =>
    exact gh_compute_congr Z bot fun _ _ _ _ => (Formula.satisfies_falsum_iff _).symm
  | truth =>
    apply gh_compute_congr Z (gh_negate Z real ad dc th index ox cover bot)
    intro _ _ x _
    simp only [Formula.satisfies_truth_iff, not_false_eq_true]
  | mem a b =>
    obtain ⟨i,rfl⟩ := rt_term_l a cl.1
    obtain ⟨j,rfl⟩ := rt_term_l b cl.2
    apply gh_compute_congr Z (gh_compute_member Z real ad dc th index ox cover bot labels (names i) (names j))
    exact fun _ _ x _ => (Formula.satisfies_mem_iff (ρ x) (.bound i) (.bound j)).symm
  | atom s hs args =>
    obtain ⟨i,hi⟩ := rt_term_l (args.get 0) (cl 0)
    obtain ⟨j,hj⟩ := rt_term_l (args.get 1) (cl 1)
    cases s with
    | subset =>
      apply gh_compute_congr Z (gh_compute_subset Z real ad dc th index ox cover bot (names i) (names j))
      intro _ _ x _
      simp only [Formula.satisfies_atom_subset_iff,hi,hj,Term.eval_bound]
      rfl
    | extensionalEq =>
      apply gh_compute_congr Z (gh_compute_equal Z real ad dc th index ox cover bot (names i) (names j))
      intro _ _ x _
      simp only [Formula.satisfies_atom_extensionalEq_iff,hi,hj,Term.eval_bound]
      exact ⟨fun h => h ▸ (fun _ => Iff.rfl),Z.1.eq_of_same_members _ _⟩
  | neg _ ih =>
    apply gh_compute_congr Z (gh_negate Z real ad dc th index ox cover (ih cl ρ names))
    exact fun _ _ _ _ => (Formula.satisfies_neg_iff ..).symm
  | conj _ _ ih jh =>
    apply gh_compute_congr Z (gh_compute_and Z real ad dc th index ox cover (ih cl.1 ρ names) (jh cl.2 ρ names))
    exact fun _ _ _ _ => (Formula.satisfies_conj_iff ..).symm
  | disj _ _ ih jh =>
    apply gh_compute_congr Z (gh_compute_or Z real ad dc th index ox cover (ih cl.1 ρ names) (jh cl.2 ρ names))
    exact fun _ _ _ _ => (Formula.satisfies_disj_iff ..).symm
  | imp _ _ ih jh =>
    apply gh_compute_congr Z (gh_compute_imp Z real ad dc th index ox cover (ih cl.1 ρ names) (jh cl.2 ρ names))
    exact fun _ _ _ _ => (Formula.satisfies_imp_iff ..).symm
  | iff _ _ ih jh =>
    apply gh_compute_congr Z (gh_compute_iff Z real ad dc th index ox cover (ih cl.1 ρ names) (jh cl.2 ρ names))
    exact fun _ _ _ _ => (Formula.satisfies_iff_iff ..).symm
  | @forallMem m a ψ _ ih =>
    obtain ⟨ac,bc⟩ := (Formula.forallMem_freeClosed a ψ).mp cl
    obtain ⟨j,rfl⟩ := rt_term_l a ac
    have h := ih bc _ (gh_name_push Z real coords labels names)
    apply gh_compute_congr Z (gh_bounded_all Z real ad dc th index ox cover bot coords
      (body := fun _ x b => Formula.satisfies ((ρ x).push b) ψ) labels (names j) h)
    exact fun _ _ x _ => (Formula.satisfies_forallMem_iff (ρ x) (.bound j) ψ).symm
  | @existsMem m a ψ _ ih =>
    obtain ⟨ac,bc⟩ := (Formula.existsMem_freeClosed a ψ).mp cl
    obtain ⟨j,rfl⟩ := rt_term_l a ac
    have h := ih bc _ (gh_name_push Z real coords labels names)
    apply gh_compute_congr Z (gh_bounded_ex Z real ad dc th index ox cover bot coords
      (body := fun _ x b => Formula.satisfies ((ρ x).push b) ψ) labels (names j) h)
    exact fun _ _ x _ => (Formula.satisfies_existsMem_iff (ρ x) (.bound j) ψ).symm

#print axioms gh_name_push
#print axioms gh_delta_tests
end UltimateL.Intro.RankMarker
