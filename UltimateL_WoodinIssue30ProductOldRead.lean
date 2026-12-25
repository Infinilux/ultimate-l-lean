import UltimateL_WoodinIssue30ProductGeneric
/-!
# The exact old table statement survives the product construction

In particular the lower bound cut, the square, and the table in each
coordinate need not come from constant rows.
-/
namespace UltimateL.Intro.WeakCollapse.FiniteShell.Ultra
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing Steel66
variable {ι : Type} (U : Ultra ι) (M : ι → Structure.{0})
local_alias "V" => U.product M
variable (N : ι → Structure.{0}) (e : ∀ i, FullMap (M i) (N i))
local_alias "D" => U.product N
local_alias "E" => U.productFull e

theorem row_range (X : Row N) (ranges : ∀ i, HasRange (e i) (X i)) :
    HasRange E (U.give N X) := by
  intro y
  obtain ⟨x,rfl⟩ := U.rep N y
  rw [U.give_mem]
  apply (U.row_equiv (fun i => ranges i (x i))).trans
  symm
  apply U.row_exists M
  intro a
  rw [U.full_give,U.give_eq]

theorem row_table (ext : ∀ i, Extensional (M i)) (A : Row M) (x : Row N)
    (G : V.Domain → Prop) (g : ∀ i, (M i).Domain → Prop)
    (law : ∀ p, G (U.give M p) ↔ U.large (fun i => g i (p i))) :
    Table E (U.give M A) G (U.give N x) ↔
      U.large (fun i => Table (e i) (A i) (g i) (x i)) := by
  unfold Steel66.Table
  apply U.row_exists M
  intro f
  apply U.row_forall M
  intro a
  rw [U.imp,U.give_mem]
  apply imp_congr_right
  intro _
  rw [U.iff,U.full_give,U.give_mem]
  apply iff_congr Iff.rfl
  apply U.row_exists M
  intro c
  rw [U.conj,law]
  exact and_congr Iff.rfl (U.row_entry M ext a c f)

theorem row_old_read (k : ∀ i, (M i).Models KP) (K : V.Models KP)
    (w Λ : Row M) (x : Row N)
    (G : V.Domain → Prop) (g : ∀ i, (M i).Domain → Prop)
    (law : ∀ p, G (U.give M p) ↔ U.large (fun i => g i (p i))) :
    OldRead E K G (U.give M w) (U.give M Λ) (U.give N x) ↔
      U.large (fun i => OldRead (e i) (k i) (g i) (w i) (Λ i) (x i)) := by
  unfold OldRead
  apply U.row_exists M
  intro a
  apply U.row_exists M
  intro A
  apply U.row_exists M
  intro B
  apply U.row_exists M
  intro S
  apply U.row_exists M
  intro F
  rw [U.conj,U.conj,U.conj,U.give_mem,U.row_standard M k K,U.row_square M k K]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_))
  apply U.row_table M N e (fun i => (k i).1)
  intro p
  rw [U.conj,U.give_mem,law]

#print axioms row_old_read
#print axioms row_range
end UltimateL.Intro.WeakCollapse.FiniteShell.Ultra
