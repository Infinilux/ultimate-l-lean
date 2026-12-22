import UltimateL_PrelimMeasure
import UltimateL_CaptureEval

/-!
# Definability of the unique measure-large value (Poveda 2.12)

The elementary substructure X need not be transitive or closed under
arbitrary intersections. We give an actual formula of the two-relation
language with parameters U and f. The graph convention is Kuratowski.
-/

namespace UltimateL.CoveringInternal

open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.InnerModel
open UltimateL.Prelim
open UltimateL.CaptureModel

universe u
variable {M : Structure.{u}} {r : M.Domain → M.Domain → Prop}
    {A X B x U S f δ : M.Domain} {n m : Nat}

/-- Lift the index change through a fresh bound variable. -/
def reindex : {n m : Nat} → Form n → (Fin n → Fin m) → Form m
  | _, _, .eq i j, g => .eq (g i) (g j)
  | _, _, .mem i j, g => .mem (g i) (g j)
  | _, _, .rel i j, g => .rel (g i) (g j)
  | _, _, .neg p, g => .neg (reindex p g)
  | _, _, .conj p q, g => .conj (reindex p g) (reindex q g)
  | _, _, .ex p, g => .ex (reindex p (push 0 (fun i => (g i).succ)))

theorem sat_reindex (r : M.Domain → M.Domain → Prop) (A : M.Domain)
    (p : Form n) (g : Fin n → Fin m) (a : Fin n → M.Domain) (b : Fin m → M.Domain)
    (hg : ∀ i, b (g i) = a i) : Sat M r A (reindex p g) b ↔ Sat M r A p a := by
  induction p generalizing m with
  | eq | mem | rel => simp only [reindex, Sat, hg]
  | neg p ih => simp only [reindex, Sat, ih g a b hg]
  | conj p q ih jh => simp only [reindex, Sat, ih g a b hg, jh g a b hg]
  | ex p ih =>
    simp only [reindex, Sat]
    apply exists_congr
    intro x
    exact and_congr_right fun _ =>
      ih (push 0 (fun i => (g i).succ)) (push x a) (push x b) (by
        intro i
        refine Fin.cases rfl (fun j => ?_) i
        simp only [push_succ, hg])

/-- Variables after the two quantifiers: y, T, i, U, f. -/
def edgeVars : Fin 3 → Fin 5 := push 2 (push 0 (fun _ => 4))

def fiberFormula : Form 3 :=
  .ex (.conj (.mem 0 2) (.neg (.ex (.conj (.mem 0 1) (.neg (reindex edgeF edgeVars))))))

def fiberParams (U f : M.Domain) : Fin 2 → M.Domain := push U (fun _ => f)

theorem fiber_sat (K : M.Models KP) (tr : M.TransitiveSet A)
    (ua : M.mem U A) (fa : M.mem f A) (xa : M.mem x A) :
    Sat M r A fiberFormula (push x (fiberParams U f)) ↔ LargeFiber (kp_pair_l K) U f x := by
  have edge (T y : M.Domain) (ya : M.mem y A) :
      Sat M r A (reindex edgeF edgeVars) (push y (push T (push x (fiberParams U f)))) ↔
      M.PairMember (kp_pair_l K) y x f := by
    refine (sat_reindex r A edgeF edgeVars (edgeArgs x y f) _ ?_).trans (edgeSat K tr ya fa xa)
    intro i
    refine Fin.cases rfl (fun j => ?_) i
    refine Fin.cases rfl (fun k => ?_) j
    simp only [edgeVars, edgeArgs, push_succ]
    rfl
  simp only [fiberFormula, Sat]
  constructor
  · rintro ⟨T, ta, tu, h⟩
    refine ⟨T, tu, fun y hy => ?_⟩
    have ya := tr T ta y hy
    exact (edge T y ya).mp (Classical.byContradiction fun hn => h ⟨y, ya, hy, hn⟩)
  · rintro ⟨T, tu, h⟩
    refine ⟨T, tr U ua T tu, tu, ?_⟩
    rintro ⟨y, ya, hy, hn⟩
    exact hn ((edge T y ya).mpr (h y hy))

/-- Large values of partial functions in X are already in X.
Even membership in a particular rank window is not needed. -/
theorem large_value_old (K : M.Models KP) (tr : M.TransitiveSet A)
    (elem : Elem M r A X) (measure : FineNormal (kp_pair_l K) δ B S U)
    (ux : M.mem U X) (fx : M.mem f X) (fn : M.IsSetFunction (kp_pair_l K) f)
    (large : LargeFiber (kp_pair_l K) U f x) : M.mem x X := by
  have fa := elem.1 _ fx
  have ua := elem.1 _ ux
  have xa : M.mem x A := by
    obtain ⟨T, ht, val⟩ := large
    obtain ⟨y, hy⟩ := measure.ultra.2.1 T ht
    obtain ⟨p, ⟨t, u, _, up, pp⟩, pg⟩ := val y hy
    exact tr u (tr p (tr f fa p pg) u ((pp u).mpr (Or.inr rfl))) x ((up x).mpr (Or.inr rfl))
  refine mem_of_definable elem ⟨2, fiberFormula, fiberParams U f, push_mem ux (fun _ => fx),
    xa, (fiber_sat K tr ua fa xa).mpr large, ?_⟩
  intro i ia h
  exact measure.unique_fiber fn ((fiber_sat K tr ua fa ia).mp h) large

end UltimateL.CoveringInternal
