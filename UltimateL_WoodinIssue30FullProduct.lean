import UltimateL_WoodinIssue30FineLists
import UltimateL_WoodinIssue30SmallCross
/-!
# Issue 30: a common ultraproduct preserves full member maps

We use this only to extract finite hypotheses. Every lower map
is taken modulo the same external ultrafilter as the ambient one.
-/
namespace UltimateL.Intro.WeakCollapse.FiniteShell
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.RankMarker

namespace Ultra
variable {ι : Type} (U : Ultra ι) (M : ι → Structure.{0})


abbrev Row (M : ι → Structure.{0}) := ∀ i, (M i).Domain

def equivalence : Setoid (Row M) where
  r x y := U.large (fun i => x i = y i)
  iseqv := ⟨fun _ => U.all (fun _ => rfl),fun h => U.mono h (fun _ e => e.symm),
    fun h k => U.mono (U.meet h k) (fun _ e => e.1.trans e.2)⟩

def product : Structure.{0} where
  Domain := Quotient (U.equivalence M)
  nonempty := ⟨Quotient.mk _ (fun i => Classical.choice (M i).nonempty)⟩
  mem a b := Quotient.liftOn₂ a b (fun x y => U.large (fun i => (M i).mem (x i) (y i))) (by
    intro x y z t xz yt
    apply propext
    apply (U.iff _ _).mp
    exact U.mono (U.meet (P:=fun i => x i = z i) (Q:=fun i => y i = t i) xz yt)
      (fun _ h => by rw [h.1,h.2]))

def give (x : Row M) : (U.product M).Domain := Quotient.mk _ x

theorem rep (x : (U.product M).Domain) : ∃ t, U.give M t = x := Quotient.exists_rep x

theorem give_eq {x y : Row M} :
    U.give M x = U.give M y ↔ U.large (fun i => x i = y i) := ⟨Quotient.exact,
      Quotient.sound (s:=U.equivalence M) (a:=x) (b:=y)⟩

theorem give_mem {x y : Row M} :
    (U.product M).mem (U.give M x) (U.give M y) ↔ U.large (fun i => (M i).mem (x i) (y i)) :=
  Iff.rfl

theorem product_ext (ext : ∀ i, Extensional (M i)) : Extensional (U.product M) := by
  constructor
  intro a b h
  obtain ⟨x,rfl⟩ := U.rep M a
  obtain ⟨y,rfl⟩ := U.rep M b
  apply (U.give_eq M).mpr
  have all := (U.forall_iff (fun i => (M i).nonempty)
    (fun i z => (M i).mem z (x i) ↔ (M i).mem z (y i))).mpr
      (fun z => (U.iff _ _).mpr (h (U.give M z)))
  exact U.mono all (fun i law => (ext i).eq_of_same_members _ _ law)

variable {M} {N : ι → Structure.{0}}
def liftMap (k : ∀ i, (M i).Domain → (N i).Domain) (x : (U.product M).Domain) :
    (U.product N).Domain :=
  Quotient.liftOn x (fun f => U.give N (fun i => k i (f i))) (by
    intro f g h
    exact (U.give_eq N).mpr (U.mono (P:=fun i => f i = g i) h (fun i e => congrArg (k i) e)))

theorem lift_give (k : ∀ i, (M i).Domain → (N i).Domain) (x : Row M) :
    U.liftMap k (U.give M x) = U.give N (fun i => k i (x i)) := rfl

def productFull (k : ∀ i, FullMap (M i) (N i)) : FullMap (U.product M) (U.product N) where
  map := U.liftMap (fun i => (k i).map)
  inj := by
    intro a b h
    obtain ⟨x,rfl⟩ := U.rep M a
    obtain ⟨y,rfl⟩ := U.rep M b
    rw [lift_give,lift_give,give_eq] at h
    exact (U.give_eq M).mpr (U.mono h (fun i e => (k i).inj e))
  full := by
    intro a b
    obtain ⟨x,rfl⟩ := U.rep M a
    obtain ⟨y,rfl⟩ := U.rep N b
    rw [lift_give,give_mem]
    constructor
    · intro h
      have vals := U.mono h (fun i e => ((k i).full _ _).mp e)
      obtain ⟨z,hz⟩ := (U.exists_iff (fun i => (M i).nonempty) _).mp vals
      refine ⟨U.give M z,(U.give_mem M).mpr (U.mono hz (fun _ h => h.1)),?_⟩
      rw [lift_give,give_eq]
      exact U.mono hz (fun _ h => h.2)
    · rintro ⟨c,hc,cy⟩
      obtain ⟨z,rfl⟩ := U.rep M c
      rw [lift_give,give_eq] at cy
      exact U.mono (U.meet ((U.give_mem M).mp hc) cy) (fun i t => t.2 ▸ (k i).mem.mpr t.1)

theorem full_give (k : ∀ i, FullMap (M i) (N i)) (x : Row M) :
    (U.productFull k).map (U.give M x) = U.give N (fun i => (k i).map (x i)) := rfl

#print axioms product_ext
#print axioms productFull
end Ultra
end UltimateL.Intro.WeakCollapse.FiniteShell
