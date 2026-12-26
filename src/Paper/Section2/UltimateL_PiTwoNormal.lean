import UltimateL_PiTwoSyntax

/-!
# Normal form for the full Project Lévy Π₂ certificate

A single Δ₀ matrix works in every ZF model of the indicated universe.
No recogniser for a preferred prenex presentation is used. The only
new slots of the final formula are the inner witness bound (slot 0)
and the outer challenge bound (slot 1), followed by the old parameter.
-/
namespace UltimateL.PiTwo
open YesMetaZFC.SetTheory
open Definitional.Project
open UltimateL.Maximality

universe u
variable {p : Bool} {k d : Nat} {χ : Formula 1 d}

noncomputable def Signed (p : Bool) (χ : Formula 1 d) : Predicate.{u} d :=
  fun _ ρ => if p then ¬ Formula.satisfies ρ χ else Formula.satisfies ρ χ

theorem compile (lev : χ.IsLevy p k) (closed : χ.FreeClosed) (low : k ≤ 2) :
    Compiles.{u} k (Signed p χ) := by
  induction lev with
  | @base p d θ h =>
    cases p
    · exact Compiles.base θ closed h
    · exact Compiles.base (.neg θ) closed (.neg h)
  | @lift p n d θ _ ih =>
    apply ((ih closed (by omega)).dual (by omega)).congr
    intro M ρ
    cases p <;> simp [Signed]
  | @neg p n d θ _ ih =>
    apply (ih closed low).congr
    intro M ρ
    cases p <;> simp [Signed,Formula.satisfies_neg_iff]
  | @conj p n d θ ψ _ _ ih jh =>
    change θ.FreeClosed ∧ ψ.FreeClosed at closed
    have a := ih closed.1 low
    have b := jh closed.2 low
    cases p
    · exact a.conj b
    · apply (a.disj b).congr
      intro M ρ
      change (¬ Formula.satisfies ρ θ ∨ ¬ Formula.satisfies ρ ψ) ↔
        ¬ (Formula.satisfies ρ θ ∧ Formula.satisfies ρ ψ)
      constructor
      · exact fun h t => h.elim (fun u => u t.1) (fun v => v t.2)
      · intro h
        by_cases t : Formula.satisfies ρ θ
        · exact .inr (fun v => h ⟨t,v⟩)
        · exact .inl t
  | @disj p n d θ ψ _ _ ih jh =>
    change θ.FreeClosed ∧ ψ.FreeClosed at closed
    have a := ih closed.1 low
    have b := jh closed.2 low
    cases p
    · exact a.disj b
    · apply (a.conj b).congr
      intro M ρ
      simp [Signed,Formula.satisfies_disj_iff]
  | @existsE n d θ _ ih =>
    apply ((ih closed low).all (by omega)).congr
    intro M ρ
    simp [Signed,Formula.satisfies_exists_iff]
  | @forallE n d θ _ ih =>
    exact (ih closed low).all (by omega)
  | @existsMem p n d t θ _ ih =>
    obtain ⟨ct,c⟩ := (Formula.existsMem_freeClosed t θ).mp closed
    have a := ih c low
    cases p
    · exact (a.someMem t ct).congr fun _ ρ => (Formula.satisfies_existsMem_iff ρ t θ).symm
    · apply (a.allMem t ct).congr
      intro M ρ
      simp [Signed]
  | @forallMem p n d t θ _ ih =>
    obtain ⟨ct,c⟩ := (Formula.forallMem_freeClosed t θ).mp closed
    have a := ih c low
    cases p
    · exact (a.allMem t ct).congr fun _ ρ => (Formula.satisfies_forallMem_iff ρ t θ).symm
    · apply (a.someMem t ct).congr
      intro M ρ
      simp [Signed,Classical.not_forall]

theorem normal_form (χ : Formula 1 1) (closed : χ.FreeClosed) (pi : χ.IsPi2) :
    ∃ φ : Matrix, ∀ (M : Structure.{u}), M.Models ZF → ∀ ρ : Env M 1,
      Formula.satisfies ρ χ ↔ Formula.satisfies ρ (piCode φ) := by
  obtain ⟨θ,c,b,h⟩ := compile.{u} pi closed (by decide)
  let φ : Matrix := ⟨⟨Definitional.ClosedFormula.of_open θ c⟩,.of_open_l b c⟩
  refine ⟨φ,fun M Z ρ => ?_⟩
  change Formula.satisfies ρ χ ↔
    ∀ x, ∃ y, Formula.satisfies ((ρ.push x).push y) φ.code.erase
  simp only [φ,Definitional.ClosedFormula.erase_of_open]
  exact (h M Z ρ).iff

end UltimateL.PiTwo

