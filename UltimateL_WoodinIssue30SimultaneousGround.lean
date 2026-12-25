import UltimateL_WoodinIssue30MatchedSamples
/-!
# Simultaneous elementarity from the actual finite reflection lists

The product ambient model extends the original model elementarily.
It is not assumed to have the same domain, or to be well-founded.
The two product collapses map elementarily to that same ambient.
-/
namespace UltimateL.Intro.WeakCollapse.Steel66
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
open Steel67 FiniteShell Relative ProductLevy
variable {M : Structure.{0}} (C : M.Models ZFC) {w Λ V b X Y pack : M.Domain}
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
abbrev Index := List Lr_formula
abbrev Constant (M : Structure.{0}) : Index → Structure.{0} := fun _ => M

variable (U : Ultra Index)
def diagonal (M : Structure.{0}) (a : M.Domain) : (U.product (Constant M)).Domain :=
  U.give (Constant M) (fun _ => a)

theorem diagonal_el (M : Structure.{0}) : Elementary (diagonal U M) := by
  intro n φ _ ρ
  have eq : image_env_l (diagonal U M) ρ = U.joint (Constant M) (fun _ => ρ) := rfl
  rw [eq,U.los]
  exact ⟨fun h => U.all (fun _ => h),fun h => Classical.byContradiction fun no =>
    U.proper (U.mono h (fun _ yes => no yes))⟩

theorem downward {W N : Structure.{0}} (ext : Extensional W) (C₀ : N.Models ZFC)
    {π : W.Domain → N.Domain} (el : Elementary π) : W.Models ZFC := by
  refine ⟨ext,fun s law => ?_⟩
  rw [Structure.satisfiesSentence_iff]
  intro f
  let ρ : Env W 0 := ⟨Fin.elim0,f⟩
  apply (el s.formula s.freeClosed ρ).mpr
  exact (Formula.closed_env_l _ s.freeClosed (funext (fun k => Fin.elim0 k))).mp
    ((Structure.satisfiesSentence_iff N s).mp (C₀.2 s law) (image_env_l π ρ).free)

theorem triangle_el {W K N : Structure.{0}} {π : W.Domain → N.Domain}
    {σ : K.Domain → N.Domain} {j : W.Domain → K.Domain}
    (p : Elementary π) (s : Elementary σ) (tri : ∀ a, σ (j a) = π a) :
    Elementary j := by
  intro n φ closed ρ
  have eq : image_env_l σ (image_env_l j ρ) = image_env_l π ρ := by
    unfold image_env_l
    rw [Env.mk.injEq]
    exact ⟨funext fun _ => tri _,funext fun _ => tri _⟩
  exact (p φ closed ρ).trans (eq ▸ (s φ closed (image_env_l j ρ)).symm)

theorem finite_to_el (fine : ∀ q, U.large (fun i => q ∈ i))
    {W N : Index → Structure.{0}} (π : ∀ i, (W i).Domain → (N i).Domain)
    (h : ∀ i, Correct i (π i)) : Elementary (U.liftMap π) :=
  U.elementary π (fun {n} φ closed => U.mono (fine ⟨n,φ,closed⟩)
    (fun i hi => h i _ hi))

include C in
theorem ambient : (U.product (Constant M)).Models ZFC :=
  U.models (Constant M) ZFC (fun _ => (ZFC.models_zf_l C).1)
    (fun s law => U.all (fun _ => C.2 s law))

#print axioms diagonal_el
#print axioms finite_to_el
#print axioms downward
end UltimateL.Intro.WeakCollapse.Steel66
