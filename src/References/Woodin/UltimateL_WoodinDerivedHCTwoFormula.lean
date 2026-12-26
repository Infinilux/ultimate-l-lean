import YesMetaZFC.SetTheory.Definitional.Project

/-! # The two-predicate witness language from Steel 6.4 -/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory

universe u
variable {M : Structure.{u}}

/-- A set-theoretic formula with the two real predicates from Lemma 6.4. -/
inductive HcTwoFormula : Nat → Type where
  | falsum {n} : HcTwoFormula n
  | equal {n} : Fin n → Fin n → HcTwoFormula n
  | member {n} : Fin n → Fin n → HcTwoFormula n
  | holds {n} : Bool → Fin n → HcTwoFormula n
  | neg {n} : HcTwoFormula n → HcTwoFormula n
  | conj {n} : HcTwoFormula n → HcTwoFormula n → HcTwoFormula n
  | existsE {n} : HcTwoFormula (n+1) → HcTwoFormula n

noncomputable def HcTwoFormula.truth (P : M.Domain → Prop) (A B : M.Domain) :
    {n : Nat} → HcTwoFormula n → (Fin n → M.Domain) → Prop
  | _, .falsum, _ => False
  | _, .equal i j, v => v i = v j
  | _, .member i j, v => M.mem (v i) (v j)
  | _, .holds a i, v => M.mem (v i) (if a then B else A)
  | _, .neg φ, v => ¬ φ.truth P A B v
  | _, .conj φ ψ, v => φ.truth P A B v ∧ ψ.truth P A B v
  | _, .existsE φ, v => ∃ x, P x ∧ φ.truth P A B (Fin.cases x v)

end UltimateL.Intro.WeakCollapse
