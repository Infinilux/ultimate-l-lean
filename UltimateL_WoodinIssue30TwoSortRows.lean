import UltimateL_WoodinIssue30ActualStarImage
/-!
# Transfer ingredients for the two-sorted shell comparison

Rows in the first sort belong to small grounds. The second sort will
contain the full generic as a set; no predicate parameter in the
first sort is incorrectly identified with an old set.
-/
namespace UltimateL.Intro.WeakCollapse.FiniteShell.Ultra
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing Steel66
variable {ι : Type} (U : Ultra ι) (M : ι → Structure.{0})
local_alias "V" => U.product M

theorem row_exists (P : V.Domain → Prop) (Q : ∀ i, (M i).Domain → Prop)
    (h : ∀ a, P (U.give M a) ↔ U.large (fun i => Q i (a i))) :
    (∃ z, P z) ↔ U.large (fun i => ∃ a, Q i a) := by
  rw [U.exists_give M,U.exists_iff (fun i => (M i).nonempty)]
  exact exists_congr h

theorem row_forall (P : V.Domain → Prop) (Q : ∀ i, (M i).Domain → Prop)
    (h : ∀ a, P (U.give M a) ↔ U.large (fun i => Q i (a i))) :
    (∀ z, P z) ↔ U.large (fun i => ∀ a, Q i a) := by
  rw [U.forall_give M,U.forall_iff (fun i => (M i).nonempty)]
  exact forall_congr' h

theorem row_equiv {P Q : ι → Prop} (h : ∀ i, P i ↔ Q i) : U.large P ↔ U.large Q :=
  (U.iff P Q).mp (U.all h)

variable (ext : ∀ i, Extensional (M i))

include ext in
theorem row_entry (a b c : Row M) :
    Entry_d V (U.give M a) (U.give M b) (U.give M c) ↔
      U.large (fun i => Entry_d (M i) (a i) (b i) (c i)) := by
  let ρ (i) : Env (M i) 3 := ⟨fun j => [a i,b i,c i].get j, fun _ => a i⟩
  apply (entry_sat_l V (U.product_ext M ext) (U.joint M ρ)
    (.bound 0) (.bound 1) (.bound 2)).symm.trans
  apply (U.los _ _ _).trans
  exact U.row_equiv (fun i => entry_sat_l (M i) (ext i) (ρ i)
    (.bound 0) (.bound 1) (.bound 2))

include ext in
theorem row_real (a b c : Row M) :
    Fn0_d (M:=V) (U.give M a) (U.give M b) (U.give M c) ↔
      U.large (fun i => Fn0_d (M:=M i) (a i) (b i) (c i)) := by
  let ρ (i) : Env (M i) 3 := ⟨fun j => [a i,b i,c i].get j, fun _ => a i⟩
  apply (fn0_sat_l (U.product_ext M ext) (U.joint M ρ)
    (.bound 0) (.bound 1) (.bound 2)).symm.trans
  apply (U.los _ _ _).trans
  exact U.row_equiv (fun i => fn0_sat_l (ext i) (ρ i)
    (.bound 0) (.bound 1) (.bound 2))

variable (k : ∀ i, (M i).Models KP) (K : V.Models KP)
include k K

theorem row_square (a b c : Row M) :
    V.IsCartesianProduct (kp_pair_l K) (U.give M a) (U.give M b) (U.give M c) ↔
      U.large (fun i => (M i).IsCartesianProduct (kp_pair_l (k i)) (a i) (b i) (c i)) := by
  let ρ (i) : Env (M i) 3 := ⟨fun j => [a i,b i,c i].get j, fun _ => a i⟩
  apply (Formula.satisfies_isCartesianProduct_iff (kp_pair_l K) (U.joint M ρ)
    (.bound 0) (.bound 1) (.bound 2)).symm.trans
  apply (U.los _ _ _).trans
  exact U.row_equiv (fun i => Formula.satisfies_isCartesianProduct_iff
    (kp_pair_l (k i)) (ρ i) (.bound 0) (.bound 1) (.bound 2))

theorem row_standard (w a A B S : Row M) :
    Standard K (U.give M w) (U.give M a) (U.give M A) (U.give M B) (U.give M S) ↔
      U.large (fun i => Standard (k i) (w i) (a i) (A i) (B i) (S i)) := by
  let ρ (i) : Env (M i) 5 := ⟨fun j => [w i,a i,A i,B i,S i].get j, fun _ => w i⟩
  apply (standard_sat_l K (U.joint M ρ)
    (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)).symm.trans
  apply (U.los _ _ _).trans
  exact U.row_equiv (fun i => standard_sat_l (k i) (ρ i)
    (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4))

#print axioms row_standard
#print axioms row_entry
end UltimateL.Intro.WeakCollapse.FiniteShell.Ultra
