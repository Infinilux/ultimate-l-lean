import YesMetaZFC.SetTheory.Definitional.Project.Hierarchy.Levy
import YesMetaZFC.Model.SetTheory.ProjectBounded

/-!
# The fixed-formula conclusion of Theorem 2.1 and its logical reflection step

`TowerMaximality` names an implication, **not** a theorem about a concrete
stationary tower. The two possible bounds on forcing closure are passed
through `box`. The formula calculation below covers the actual syntactic
fragment ∀x ∃y Δ₀(y,x,b); it does not claim a normal-form theorem.
-/
set_option autoImplicit false
namespace UltimateL.Maximality
open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
universe u v

/-- For fixed J and φ, evaluate both sides on objects of the ambient V[J].
`inM` cuts out the target of the generic embedding; `box` is interpreted
*there*, while `sat` is interpreted in V[J]. -/
def TowerMaximality (VJ : Structure.{u}) (inM box sat : VJ.Domain → Prop) : Prop :=
  ∀ a, inM a → box a → sat a

/-- The Δ₀ matrix has the slots y, x, b, in this order. -/
abbrev Matrix := Delta0BinarySchema 1

noncomputable def existsCode (φ : Matrix) : Formula 1 2 := .existsE φ.code.erase
noncomputable def piCode (φ : Matrix) : Formula 1 1 := .forallE (existsCode φ)

theorem existsCode_sigma1 (φ : Matrix) : (existsCode φ).IsSigma1 :=
  .existsE (.lift (.base φ.delta0))

theorem piCode_pi2 (φ : Matrix) : (piCode φ).IsPi2 :=
  .forallE (.lift (existsCode_sigma1 φ))

/-- The free-variable assignment is immaterial for this closed matrix. -/
def env (M : Structure.{u}) (b : M.Domain) : Env M 1 := ⟨fun _ => b, fun _ => b⟩

noncomputable def Sat (M : Structure.{u}) (φ : Matrix) (b : M.Domain) : Prop :=
  Formula.satisfies (env M b) (piCode φ)

noncomputable def MatrixSat (M : Structure.{u}) (φ : Matrix) (b x y : M.Domain) : Prop :=
  Formula.satisfies (((env M b).push x).push y) φ.code.erase

theorem sat_iff (M : Structure.{u}) (φ : Matrix) (b : M.Domain) :
    Sat M φ b ↔ ∀ x : M.Domain, ∃ y : M.Domain, MatrixSat M φ b x y := Iff.rfl

/-- Downward reflection for Σ₁ formulas with finite parameters.
It is an assumption about the smaller rank, not a consequence of transitivity. -/
def SigmaOneCorrect {M : Structure.{u}} {N : Structure.{v}} (e : M.Domain → N.Domain) : Prop :=
  ∀ {n : Nat} (ψ : Formula 1 n), ψ.IsSigma1 → ∀ ρ : Env M n,
    Formula.satisfies (image_env_l e ρ) ψ → Formula.satisfies ρ ψ

theorem pi2_down {M : Structure.{u}} {N : Structure.{v}}
    (e : M.Domain → N.Domain) (correct : SigmaOneCorrect (M := M) (N := N) e)
    (φ : Matrix) (b : M.Domain) (h : Sat N φ (e b)) : Sat M φ b := by
  change ∀ x : M.Domain, Formula.satisfies ((env M b).push x) (existsCode φ)
  intro x
  apply correct (existsCode φ) (existsCode_sigma1 φ)
  rw [image_env_push_l]
  exact (sat_iff N φ _).mp h (e x)

theorem sigma2_up {M : Structure.{u}} {N : Structure.{v}}
    (e : M.Domain → N.Domain) (correct : SigmaOneCorrect (M := M) (N := N) e)
    (φ : Matrix) (b : M.Domain) (h : ¬Sat M φ b) : ¬Sat N φ (e b) :=
  fun h' => h (pi2_down e correct φ b h')

end UltimateL.Maximality
