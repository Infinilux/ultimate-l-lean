import UltimateL_TreeComplement
import UltimateL_TowerMaximality

/-!
Forcing transfer for the literal, one-parameter directed box of Theorem 2.1.
This file is independent of the choice of AST normalizer.
-/

namespace UltimateL.PiTwoForcing
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Sealing UltimateL.CoveringInternal
open UltimateL.Intro
universe u
variable {M : Structure.{u}}

/-- Semantic implication in all ZF models lifts to forcing under a nonzero
condition for any internal forcing order, including a zero distinct from P.
No external countability or well-foundedness is assumed. -/
theorem forces_consequence_at_zero {n : Nat} (φ ψ : Formula 1 n)
    (hφ : φ.FreeClosed) (hψ : ψ.FreeClosed)
    (valid : ∀ (N : Structure.{u}), N.Models ZF → ∀ ξ : Env N n,
      Formula.satisfies ξ φ → Formula.satisfies ξ ψ)
    (Z : M.Models ZF) {P U z b} (O : Cond_order_d M P U z)
    (hb : M.mem b P) (ne : b ≠ z) (τ : Fin n → M.Domain)
    (hn : ∀ i, Name_d M P (τ i))
    (force : Forces_d M P U z φ ⟨τ,fun _ => b⟩ b) :
    Forces_d M P U z ψ ⟨τ,fun _ => b⟩ b := by
  let ρ : Env M (n + 4) := ⟨Fin.cases P (Fin.cases U (Fin.cases z (Fin.cases b τ))),fun _ => b⟩
  let e : Fin n → Term (n + 4) := fun i => .bound (i.succ.succ.succ.succ)
  let α : Fin 4 → Term (n + 4) := fun i => .bound (Fin.castLE (by omega) i)
  have eq (i : Fin n) : (e i).eval ρ = τ i := rfl
  have p : (α 0).eval ρ = P := rfl
  have r : (α 1).eval ρ = U := rfl
  have s : (α 2).eval ρ = z := rfl
  have t : (α 3).eval ρ = b := rfl
  have ord : Cond_order_d M ((α 0).eval ρ) ((α 1).eval ρ) ((α 2).eval ρ) := by
    rw [p,r,s]; exact O
  have name (i) : Name_d M ((α 0).eval ρ) ((e i).eval ρ) := by
    rw [p,eq i]; exact hn i
  have pos : M.mem ((α 3).eval ρ) ((α 0).eval ρ) := by rw [t,p]; exact hb
  have diff : (α 3).eval ρ ≠ (α 2).eval ρ := by rw [t,s]; exact ne
  have prem : Formula.satisfies ρ (force_at_m φ e (α 0) (α 1) (α 2) (α 3)) := by
    apply (force_at_sat_l _ _ _ _ _ _ _).mpr
    rw [p,r,s,t]
    exact (forces_env_l Z.1 _ hφ _ _ eq _).mpr force
  have out := forces_of_countable_generics_l (Γ := ZF) ψ hψ
    (force_at_m φ e (α 0) (α 1) (α 2) (α 3))
    (force_at_closed_l _ _ _ _ _ _ hφ (fun _ => rfl) rfl rfl rfl rfl)
    e (α 0) (α 1) (α 2) (α 3) (fun _ => rfl) rfl rfl rfl rfl
    (fun N ZN _ _ η O' _ _ _ input _ g gb ξ values => by
      have f := (force_at_sat_l _ _ _ _ _ _ _).mp input
      have truth := (forcing_closed_truth_l ZN O' g φ hφ _ ξ values).mp ⟨_,gb,f⟩
      exact valid _ (preserves_zf_l O' ZN g) ξ truth)
    Z Z ρ ord name pos diff prem
  rw [p,r,s,t] at out
  exact (forces_env_l Z.1 _ hψ _ _ eq _).mp out

/-- The modal premise at a literal formula, without pre-selecting a matrix. -/
def FormulaDirectedBox (C : M.Models ZFC) (χ : Formula 1 1) (κ b : M.Domain) : Prop :=
  ∀ P Q z, Cond_order_d M P Q z → DirectedClosed C P Q z κ →
    ∀ p, M.mem p P → p ≠ z →
      ∃ τ : Fin 1 → M.Domain, Check_d M p b (τ 0) ∧
        Forces_d M P Q z χ ⟨τ,fun _ => p⟩ p

theorem formula_box_imp (C : M.Models ZFC) {χ ψ : Formula 1 1}
    (hχ : χ.FreeClosed) (hψ : ψ.FreeClosed)
    (valid : ∀ (N : Structure.{u}), N.Models ZF → ∀ ξ : Env N 1,
      Formula.satisfies ξ χ → Formula.satisfies ξ ψ)
    (κ b : M.Domain) (box : FormulaDirectedBox C χ κ b) :
    FormulaDirectedBox C ψ κ b := by
  intro P Q z ord directed p hp ne
  obtain ⟨τ,ck,force⟩ := box P Q z ord directed p hp ne
  have names : ∀ i, Name_d M P (τ i) :=
    Fin.cases (check_name_l M (check_range_l M (ZFC.models_zf_l C)) hp ck)
      (fun i => i.elim0)
  exact ⟨τ,ck,forces_consequence_at_zero χ ψ hχ hψ valid
    (ZFC.models_zf_l C) ord hp ne τ names force⟩

/-- Pointwise equivalence in ZF suffices to transport the exact directed
box, with the same checked name and forcing condition in each direction. -/
theorem formula_box_iff_matrix (C : M.Models ZFC) (χ : Formula 1 1)
    (hχ : χ.FreeClosed) (φ : Matrix)
    (equiv : ∀ (N : Structure.{u}), N.Models ZF → ∀ ξ : Env N 1,
      Formula.satisfies ξ χ ↔ Formula.satisfies ξ (piCode φ))
    (κ b : M.Domain) : FormulaDirectedBox C χ κ b ↔ MatrixDirectedBox C φ κ b := by
  change FormulaDirectedBox C χ κ b ↔ FormulaDirectedBox C (piCode φ) κ b
  exact ⟨formula_box_imp C hχ φ.code.closed (fun N h ξ => (equiv N h ξ).mp) κ b,
    formula_box_imp C φ.code.closed hχ (fun N h ξ => (equiv N h ξ).mpr) κ b⟩

#print axioms forces_consequence_at_zero
#print axioms formula_box_iff_matrix
end UltimateL.PiTwoForcing
