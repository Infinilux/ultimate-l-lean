import YesMetaZFC.SetTheory.Collection
import YesMetaZFC.SetTheory.SetConstruction
import YesMetaZFC.SetTheory.Definitional.Project.Hierarchy.Substitution
import UltimateL_Maximality

/-!
# Two bounds for a Lévy formula

The outer bound x collects challenges, the inner bound y collects
witnesses. A matrix gets easier as x shrinks or y grows. At level
one y is unused; at level zero both are unused. Sets collecting
all the required witnesses are built *inside* the ZF model; no
external well-foundedness or standardness is used.
-/
namespace UltimateL.PiTwo
open YesMetaZFC.SetTheory
open Definitional.Project

universe u
variable {M : Structure.{u}} {k : Nat} {P Q : Prop}
  {A B : M.Domain → M.Domain → Prop}

structure Bounds (M : Structure.{u}) (k : Nat) (P : Prop)
    (A : M.Domain → M.Domain → Prop) : Prop where
  mono : ∀ {x y a b}, (0 < k → M.MemberSubset a x) → (1 < k → M.MemberSubset y b) →
    A x y → A a b
  yes : P → ∀ x, ∃ y, A x y
  no : ¬P → ∃ x, ∀ y, ¬ A x y

namespace Bounds

theorem iff (h : Bounds M k P A) : P ↔ ∀ x, ∃ y, A x y := by
  refine ⟨h.yes,fun t => Classical.byContradiction fun n => ?_⟩
  obtain ⟨x,hx⟩ := h.no n
  obtain ⟨y,hy⟩ := t x
  exact hx y hy

theorem congr (h : Bounds M k P A) (e : P ↔ Q) (f : ∀ x y, A x y ↔ B x y) :
    Bounds M k Q B := by
  rw [←propext e, ←show A = B from funext (fun x => funext (fun y => propext (f x y)))]
  exact h

theorem base (Z : M.Models ZF) (P : Prop) : Bounds M 0 P (fun _ _ => P) := by
  obtain ⟨x,_⟩ := KP.exists_empty (ZF.modelsKP Z)
  exact ⟨fun _ _ h => h,fun h _ => ⟨x,h⟩,fun h => ⟨x,fun _ => h⟩⟩

theorem dual (h : Bounds M k P A) (Z : M.Models ZF) (small : k < 2) :
    Bounds M (k+1) (¬P) (fun x y => ¬ A y x) := by
  constructor
  · intro x y a b l r h₁ h₂
    exact h₁ (h.mono (fun _ => r (by omega)) (fun _ => l (by omega)) h₂)
  · intro n x
    obtain ⟨y,hy⟩ := h.no n
    exact ⟨y,hy x⟩
  · intro n
    obtain ⟨x,_⟩ := KP.exists_empty (ZF.modelsKP Z)
    refine ⟨x,fun y ny => ?_⟩
    obtain ⟨z,hz⟩ := h.yes (Classical.byContradiction n) y
    exact ny (h.mono (fun _ _ t => t) (fun _ => by omega) hz)

theorem conj (h : Bounds M k P A) (g : Bounds M k Q B) (Z : M.Models ZF) :
    Bounds M k (P ∧ Q) (fun x y => A x y ∧ B x y) := by
  constructor
  · exact fun l r t => ⟨h.mono l r t.1,g.mono l r t.2⟩
  · intro ok x
    obtain ⟨y,hy⟩ := h.yes ok.1 x
    obtain ⟨z,hz⟩ := g.yes ok.2 x
    obtain ⟨w,hw⟩ := KP.exists_unionOfTwo (ZF.modelsKP Z) y z
    exact ⟨w,h.mono (fun _ _ t => t) (fun _ i t => (hw i).mpr (.inl t)) hy,
      g.mono (fun _ _ t => t) (fun _ i t => (hw i).mpr (.inr t)) hz⟩
  · intro no
    by_cases p : P
    · obtain ⟨x,hx⟩ := g.no (fun q => no ⟨p,q⟩)
      exact ⟨x,fun y t => hx y t.2⟩
    · obtain ⟨x,hx⟩ := h.no p
      exact ⟨x,fun y t => hx y t.1⟩

theorem disj (h : Bounds M k P A) (g : Bounds M k Q B) (Z : M.Models ZF) :
    Bounds M k (P ∨ Q) (fun x y => A x y ∨ B x y) := by
  constructor
  · exact fun l r => Or.imp (h.mono l r) (g.mono l r)
  · rintro (p|q) x
    · obtain ⟨y,hy⟩ := h.yes p x
      exact ⟨y,.inl hy⟩
    · obtain ⟨y,hy⟩ := g.yes q x
      exact ⟨y,.inr hy⟩
  · intro no
    obtain ⟨x,hx⟩ := h.no (fun p => no (.inl p))
    obtain ⟨z,hz⟩ := g.no (fun q => no (.inr q))
    obtain ⟨w,hw⟩ := KP.exists_unionOfTwo (ZF.modelsKP Z) x z
    exact ⟨w,fun y t => t.elim
      (fun a => hx y (h.mono (fun _ i t => (hw i).mpr (.inl t)) (fun _ _ t => t) a))
      (fun b => hz y (g.mono (fun _ i t => (hw i).mpr (.inr t)) (fun _ _ t => t) b))⟩


/-- The role of the three top slots is y, x, z at input, where z
is the new bound variable. In the collection schema the two first
slots must be the output and input respectively, i.e. y, z, x. -/
def exchange {d : Nat} : Fin (d+3) → Fin (d+3) :=
  Fin.cases 0 (Fin.cases 2 (Fin.cases 1 (fun i => i.succ.succ.succ)))

variable {d : Nat} (ρ : Env M d) (θ : Formula 1 (d+3))

noncomputable def eval3 (z x y : M.Domain) : Prop :=
  Formula.satisfies (((ρ.push z).push x).push y) θ

theorem exchange_eq (x z y : M.Domain) :
    (((ρ.push x).push z).push y).reindex exchange =
      ((ρ.push z).push x).push y := by
  rw [Env.mk.injEq]
  refine ⟨?_,rfl⟩
  funext i
  exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))) i

variable {A' : M.Domain → Prop}
  (closed : θ.FreeClosed) (Z : M.Models ZF)
  (h : ∀ z, Bounds M k (A' z) (eval3 ρ θ z))

include closed Z h

/-- A single set of witnesses suffices for all tests in the set a,
even if a is nonstandard externally. -/
theorem uniform_yes (a x : M.Domain) (ok : ∀ z, M.mem z a → A' z) :
    ∃ y, ∀ z, M.mem z a → eval3 ρ θ z x y := by
  have cl := (Definitional.Formula.freeClosed_rename exchange θ).mpr closed
  let sch : BinarySchema (d+1) := ⟨Definitional.ClosedFormula.of_open _ cl⟩
  have eq (z y : M.Domain) :
      sch.denote (ρ.push x) z y ↔ eval3 ρ θ z x y := by
    rw [BinarySchema.denote_iff]
    simp only [sch,Definitional.ClosedFormula.erase_of_open,Formula.satisfies_rename,exchange_eq]
    rfl
  have total (z : M.Domain) (hz : M.mem z a) : ∃ y, sch.denote (ρ.push x) z y := by
    obtain ⟨y,hy⟩ := (h z).yes (ok z hz) x
    exact ⟨y,(eq z y).mpr hy⟩
  obtain ⟨S,col⟩ := ZF.collection_exists_d Z sch (ρ.push x) a total
  obtain ⟨Y,hit⟩ := KP.exists_union (ZF.modelsKP Z) S
  refine ⟨Y,fun z hz => ?_⟩
  obtain ⟨y,ys,hy⟩ := col _ hz
  exact (h z).mono (fun _ _ t => t) (fun _ i t => (hit i).mpr ⟨y,ys,t⟩) ((eq z y).mp hy)

/-- Dually, if every possible witness in a fails, collect a common
set of challenges defeating all of them. -/
theorem uniform_no (a : M.Domain) (no : ¬∃ z, M.mem z a ∧ A' z) :
    ∃ x, ∀ z, M.mem z a → ∀ y, ¬ eval3 ρ θ z x y := by
  have cl : (.forallE (.neg θ) : Formula 1 (d+2)).FreeClosed := closed
  let sch : BinarySchema d := ⟨Definitional.ClosedFormula.of_open _ cl⟩
  have eq (z x : M.Domain) :
      sch.denote ρ z x ↔ ∀ y, ¬ eval3 ρ θ z x y := by
    rw [BinarySchema.denote_iff]
    simp only [sch,Definitional.ClosedFormula.erase_of_open]
    rfl
  have total (z : M.Domain) (hz : M.mem z a) : ∃ x, sch.denote ρ z x := by
    obtain ⟨x,hx⟩ := (h z).no (fun ok => no ⟨z,hz,ok⟩)
    exact ⟨x,(eq z x).mpr hx⟩
  obtain ⟨S,col⟩ := ZF.collection_exists_d Z sch ρ a total
  obtain ⟨X,hit⟩ := KP.exists_union (ZF.modelsKP Z) S
  refine ⟨X,fun z hz y ok => ?_⟩
  obtain ⟨x,xs,hx⟩ := col _ hz
  exact (eq z x).mp hx y
    ((h z).mono (fun _ i t => (hit i).mpr ⟨x,xs,t⟩) (fun _ _ t => t) ok)

theorem allMem (a : M.Domain) :
    Bounds M k (∀ z, M.mem z a → A' z)
      (fun x y => ∀ z, M.mem z a → eval3 ρ θ z x y) := by
  constructor
  · exact fun l r ok z hz => (h z).mono l r (ok z hz)
  · exact fun ok x => uniform_yes ρ θ closed Z h a x ok
  · intro no
    obtain ⟨z,hz,neg⟩ : ∃ z, M.mem z a ∧ ¬ A' z := by
      apply Classical.byContradiction
      exact fun q => no (fun z hz => Classical.byContradiction fun r => q ⟨z,hz,r⟩)
    obtain ⟨x,neg⟩ := (h z).no neg
    exact ⟨x,fun y ok => neg y (ok z hz)⟩

theorem someMem (a : M.Domain) :
    Bounds M k (∃ z, M.mem z a ∧ A' z)
      (fun x y => ∃ z, M.mem z a ∧ eval3 ρ θ z x y) := by
  constructor
  · rintro _ _ _ _ l r ⟨z,hz,ok⟩
    exact ⟨z,hz,(h z).mono l r ok⟩
  · rintro ⟨z,hz,ok⟩ x
    obtain ⟨y,yes⟩ := (h z).yes ok x
    exact ⟨y,z,hz,yes⟩
  · intro no
    obtain ⟨x,neg⟩ := uniform_no ρ θ closed Z h a no
    exact ⟨x,fun y ⟨z,hz,ok⟩ => neg z hz y ok⟩

/-- An unbounded universal may be challenged at any z by adjoining z
to a challenge set for the body. Conversely only tests inside x have
to be met at once, so internal collection suffices. -/
theorem all (active : 0 < k) :
    Bounds M k (∀ z, A' z)
      (fun x y => ∀ z, M.mem z x → eval3 ρ θ z x y) := by
  constructor
  · exact fun l r ok z hz => (h z).mono l r (ok z (l active _ hz))
  · exact fun ok x => uniform_yes ρ θ closed Z h x x (fun z _ => ok z)
  · intro no
    obtain ⟨z,neg⟩ := Classical.not_forall.mp no
    obtain ⟨x,bad⟩ := (h z).no neg
    obtain ⟨a,hit⟩ := KP.exists_insert (ZF.modelsKP Z) x z
    refine ⟨a,fun y ok => bad y ?_⟩
    exact (h z).mono (fun _ i t => (hit i).mpr (.inl t)) (fun _ _ t => t)
      (ok z ((hit z).mpr (.inr rfl)))

end Bounds
end UltimateL.PiTwo

