import UltimateL_PiTwoBounds

/-!
# A uniform bounded matrix in the original syntax

For a positive Π-level subformula we retain its truth value; at a
Σ-level we represent its negation. Negation and passage up a level
are therefore different operations. In particular lifting the rank
swaps the two fresh de Bruijn slots before negating the matrix.
-/
namespace UltimateL.PiTwo
open YesMetaZFC.SetTheory
open Definitional.Project
open UltimateL.Maximality

universe u
variable {k d : Nat}

noncomputable def eval2 {M : Structure.{u}} (ρ : Env M d)
    (θ : Formula 1 (d+2)) (x y : M.Domain) : Prop :=
  Formula.satisfies ((ρ.push x).push y) θ

abbrev Predicate (d : Nat) := ∀ (M : Structure.{u}), Env M d → Prop

def Compiles (k : Nat) (P : Predicate.{u} d) : Prop :=
  ∃ θ : Formula 1 (d+2), θ.FreeClosed ∧ θ.IsDelta0 ∧
    ∀ (M : Structure.{u}), M.Models ZF → ∀ ρ, Bounds M k (P M ρ) (eval2 ρ θ)

namespace Compiles

variable {P Q : Predicate.{u} d} {M : Structure.{u}}

theorem congr (h : Compiles k P) (e : ∀ M ρ, P M ρ ↔ Q M ρ) : Compiles k Q := by
  have eq := funext (fun M => funext (fun ρ => propext (e M ρ)))
  exact eq ▸ h

theorem base (θ : Formula 1 d) (c : θ.FreeClosed) (b : θ.IsDelta0) :
    Compiles.{u} 0 (fun M ρ => Formula.satisfies (ρ : Env M d) θ) := by
  let lift : Fin d → Fin (d+2) := fun i => i.succ.succ
  refine ⟨θ.rename lift,(Definitional.Formula.freeClosed_rename lift θ).mpr c,
    b.rename_l lift,fun M Z ρ => ?_⟩
  apply (Bounds.base Z (Formula.satisfies ρ θ)).congr Iff.rfl
  intro x y
  exact (Formula.satisfies_rename ((ρ.push x).push y) lift θ).symm

def swap : Fin (d+2) → Fin (d+2) :=
  Fin.cases 1 (Fin.cases 0 (fun i => i.succ.succ))

theorem swap_eq (ρ : Env M d) (x y : M.Domain) :
    ((ρ.push x).push y).reindex swap = (ρ.push y).push x := by
  rw [Env.mk.injEq]
  refine ⟨?_,rfl⟩
  funext i
  exact Fin.cases rfl (Fin.cases rfl (fun _ => rfl)) i

theorem dual (h : Compiles k P) (low : k < 2) :
    Compiles (k+1) (fun M ρ => ¬P M ρ) := by
  obtain ⟨θ,c,b,h⟩ := h
  refine ⟨.neg (θ.rename swap),(Definitional.Formula.freeClosed_rename swap θ).mpr c,
    .neg (b.rename_l swap),fun M Z ρ => ?_⟩
  apply ((h M Z ρ).dual Z low).congr Iff.rfl
  intro x y
  simp only [eval2, Formula.satisfies_neg_iff, Formula.satisfies_rename, swap_eq]

theorem conj (h : Compiles k P) (g : Compiles k Q) :
    Compiles k (fun M ρ => P M ρ ∧ Q M ρ) := by
  obtain ⟨θ,c,b,h⟩ := h
  obtain ⟨ψ,l,r,g⟩ := g
  exact ⟨.conj θ ψ,⟨c,l⟩,.conj b r,fun M Z ρ =>
    ((h M Z ρ).conj (g M Z ρ) Z).congr Iff.rfl (fun _ _ => Iff.rfl)⟩

theorem disj (h : Compiles k P) (g : Compiles k Q) :
    Compiles k (fun M ρ => P M ρ ∨ Q M ρ) := by
  obtain ⟨θ,c,b,h⟩ := h
  obtain ⟨ψ,l,r,g⟩ := g
  exact ⟨.disj θ ψ,⟨c,l⟩,.disj b r,fun M Z ρ =>
    ((h M Z ρ).disj (g M Z ρ) Z).congr Iff.rfl (fun _ _ => Iff.rfl)⟩

/-- In the source matrix the three top slots are y,x,z; the target
has just pushed z, so its three top slots are z,y,x. -/
def cycle : Fin (d+3) → Fin (d+3) :=
  Fin.cases 1 (Fin.cases 2 (Fin.cases 0 (fun i => i.succ.succ.succ)))

theorem cycle_eq (ρ : Env M d) (x y z : M.Domain) :
    (((ρ.push x).push y).push z).reindex cycle = ((ρ.push z).push x).push y := by
  rw [Env.mk.injEq]
  refine ⟨?_,rfl⟩
  funext i
  exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))) i

variable {S : Predicate.{u} (d+1)}

theorem allMem (h : Compiles k S) (t : Term d) (ct : t.freeSupport = []) :
    Compiles k (fun M ρ => ∀ z, M.mem z (t.eval ρ) → S M (ρ.push z)) := by
  obtain ⟨θ,c,b,h⟩ := h
  refine ⟨Formula.forallMem t.weaken.weaken (θ.rename cycle),?_,
    .forallMem _ (b.rename_l cycle),fun M Z ρ => ?_⟩
  · exact (Formula.forallMem_freeClosed _ _).mpr ⟨by simpa only
      [Definitional.Term.freeSupport_weaken] using ct,
      (Definitional.Formula.freeClosed_rename cycle θ).mpr c⟩
  apply (Bounds.allMem ρ θ (A' := fun z => S M (ρ.push z)) c Z
    (fun z => h M Z (ρ.push z)) (t.eval ρ)).congr Iff.rfl
  intro x y
  simp only [eval2,Bounds.eval3,Formula.satisfies_forallMem_iff,
    Definitional.Term.eval_weaken,Formula.satisfies_rename,cycle_eq]

theorem someMem (h : Compiles k S) (t : Term d) (ct : t.freeSupport = []) :
    Compiles k (fun M ρ => ∃ z, M.mem z (t.eval ρ) ∧ S M (ρ.push z)) := by
  obtain ⟨θ,c,b,h⟩ := h
  refine ⟨Formula.existsMem t.weaken.weaken (θ.rename cycle),?_,
    .existsMem _ (b.rename_l cycle),fun M Z ρ => ?_⟩
  · exact (Formula.existsMem_freeClosed _ _).mpr ⟨by simpa only
      [Definitional.Term.freeSupport_weaken] using ct,
      (Definitional.Formula.freeClosed_rename cycle θ).mpr c⟩
  apply (Bounds.someMem ρ θ (A' := fun z => S M (ρ.push z)) c Z
    (fun z => h M Z (ρ.push z)) (t.eval ρ)).congr Iff.rfl
  intro x y
  simp only [eval2,Bounds.eval3,Formula.satisfies_existsMem_iff,
    Definitional.Term.eval_weaken,Formula.satisfies_rename,cycle_eq]

theorem all (h : Compiles k S) (active : 0 < k) :
    Compiles k (fun M (ρ : Env M d) => ∀ z, S M (ρ.push z)) := by
  obtain ⟨θ,c,b,h⟩ := h
  refine ⟨Formula.forallMem (.bound 1) (θ.rename cycle),?_,
    .forallMem _ (b.rename_l cycle),fun M Z ρ => ?_⟩
  · exact (Formula.forallMem_freeClosed _ _).mpr
      ⟨rfl,(Definitional.Formula.freeClosed_rename cycle θ).mpr c⟩
  apply (Bounds.all ρ θ (A' := fun z => S M (ρ.push z)) c Z
    (fun z => h M Z (ρ.push z)) active).congr Iff.rfl
  intro x y
  simp only [eval2,Bounds.eval3,Formula.satisfies_forallMem_iff,Term.eval_bound_one_push,
    Term.eval_bound_zero_push,Formula.satisfies_rename,cycle_eq]

end Compiles

end UltimateL.PiTwo

