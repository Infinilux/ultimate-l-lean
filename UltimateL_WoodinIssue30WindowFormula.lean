import UltimateL_WoodinIssue30TransferQuestion
/-!
# A single finite formula for the old read model

Only finite_comparison's requested ZF laws are included. No model of
the full theory inside the read model is demanded.
-/
namespace UltimateL.Intro.WeakCollapse.Steel66.Window
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
open Steel67 FiniteShell Relative ProductLevy Symmetric
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {n : Nat}

def Respects (M : Structure.{0}) (L : List Request) : Prop :=
  ∀ s, Request.law s ∈ L → ZF s → M.SatisfiesSentence s

open Classical in
noncomputable def laws (n : Nat) : List Request → Formula 1 n
  | [] => .truth
  | .preserves _ _ :: L => laws n L
  | .law s :: L => if ZF s then .conj (s.formula.bind Fin.elim0) (laws n L) else laws n L

theorem laws_closed (n : Nat) (L : List Request) : (laws n L).FreeClosed := by
  induction L with
  | nil => exact by simp [laws,Definitional.Formula.FreeClosed]
  | cons a L ih =>
    cases a with
    | preserves => exact ih
    | law s =>
      rw [laws]
      split
      · exact ⟨(Definitional.Formula.freeClosed_bind_iff_of_closed _
          (fun i => i.elim0) _).mpr s.freeClosed,ih⟩
      · exact ih

theorem sentence (s : Sentence) (ρ : Env M n) :
    Formula.satisfies ρ (s.formula.bind Fin.elim0) ↔ M.SatisfiesSentence s := by
  rw [Formula.satisfies_bind,Structure.satisfiesSentence_iff]
  constructor
  · exact fun h f => (Formula.closed_env_l _ s.freeClosed (funext fun i => i.elim0)).mp h
  · exact fun h => (Formula.closed_env_l _ s.freeClosed (funext fun i => i.elim0)).mp (h ρ.free)

theorem laws_sat (L : List Request) (ρ : Env M n) :
    Formula.satisfies ρ (laws n L) ↔ Respects M L := by
  induction L with
  | nil => simp [laws,Respects,Formula.satisfies_truth_iff]
  | cons a L ih =>
    cases a with
    | preserves =>
      rw [laws,ih]
      simp [Respects]
    | law s =>
      rw [laws]
      by_cases ok : ZF s
      · rw [ite_eq_left ok,Formula.satisfies_conj_iff,sentence,ih]
        exact ⟨fun h t ht law => (List.mem_cons.mp ht).elim
          (fun eq => (Request.law.inj eq).symm ▸ h.1) (fun m => h.2 t m law),
          fun h => ⟨h s (by simp) ok,fun t ht law => h t (List.mem_cons_of_mem _ ht) law⟩⟩
      · rw [ite_eq_right ok,ih]
        exact ⟨fun h t ht law => (List.mem_cons.mp ht).elim
          (fun eq => (ok (Request.law.inj eq ▸ law)).elim) (fun m => h t m law),
          fun h t ht law => h t (List.mem_cons_of_mem _ ht) law⟩

noncomputable def contents (ψ : Rt_form_m 4) (L : List Request) : Formula 1 10 :=
  .conj (laws 10 L) (fromLeft_m ψ)

theorem contents_closed (ψ : Rt_form_m 4) (L : List Request) :
    (contents ψ L).FreeClosed := ⟨laws_closed _ _,fromLeft_m_freeClosed ψ⟩

theorem contents_sat (ψ : Rt_form_m 4) (L : List Request) (ρ : Env M 10) :
    Formula.satisfies ρ (contents ψ L) ↔ Respects M L ∧ Formula.satisfies ρ (fromLeft_m ψ) :=
  (Formula.satisfies_conj_iff _ _ _).trans (and_congr (laws_sat _ _) Iff.rfl)

noncomputable def allIn (n : Nat) (is : List (Fin n)) : Formula 1 (n+1) :=
  is.foldr (fun i f => .conj (.mem (.bound i.succ) .newest) f) .truth

theorem allIn_closed (n : Nat) (is : List (Fin n)) : (allIn n is).FreeClosed := by
  induction is with
  | nil => exact trivial
  | cons i is ih => exact ⟨⟨rfl,rfl⟩,ih⟩

theorem allIn_sat (ρ : Env M n) (X : M.Domain) (is : List (Fin n)) :
    Formula.satisfies (ρ.push X) (allIn n is) ↔ ∀ i ∈ is, M.mem (ρ.bound i) X := by
  unfold allIn
  induction is with
  | nil => simp [Formula.satisfies_truth_iff]
  | cons i is ih =>
    rw [List.foldr_cons,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,ih]
    exact ⟨fun p j h => (List.mem_cons.mp h).elim (fun eq => eq.symm ▸ p.1) (p.2 j),
      fun p => ⟨p i (by simp),fun j hj => p j (List.mem_cons_of_mem _ hj)⟩⟩

noncomputable def layer (φ : Formula 1 n) : Formula 1 n :=
  .existsE (.conj (Formula.isTransitive .newest) (.conj (allIn n (List.finRange n))
    (lr_rel_m φ .newest (fun i => .bound i.succ))))

theorem layer_closed {φ : Formula 1 n} (closed : φ.FreeClosed) : (layer φ).FreeClosed :=
  ⟨Formula.isTransitive_freeClosed _ rfl,allIn_closed _ _,
    lr_rel_closed_l φ closed _ _ rfl (fun _ => rfl)⟩

theorem layer_sat (φ : Formula 1 n) (ρ : Env M n) :
    Formula.satisfies ρ (layer φ) ↔
    ∃ X, M.TransitiveSet X ∧ (∀ i, M.mem (ρ.bound i) X) ∧
      Formula.satisfies (ρ.push X) (lr_rel_m φ .newest (fun i => .bound i.succ)) := by
  unfold layer
  rw [Formula.satisfies_exists_iff]
  apply exists_congr
  intro X
  rw [Formula.satisfies_conj_iff,Formula.satisfies_isTransitive_iff,
    Formula.satisfies_conj_iff,allIn_sat]
  simp only [List.mem_finRange,forall_const]
  exact Iff.rfl

#print axioms layer_sat
#print axioms contents_sat
end UltimateL.Intro.WeakCollapse.Steel66.Window
