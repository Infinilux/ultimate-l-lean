import UltimateL_SteelRQProjection

/-!
# Finite orbit maps and the prefix pushforward identity

This module isolates the exact algebraic calculation behind the desired
finite-dimensional RQ measures. It proves the prefix identity for orbit
vectors and its pushforward-measure consequence for arbitrary set
predicates. It also records the pushforward equations already implied by
the one-point Steel projection system.

Important boundary: the orbit calculation is over the external natural
numbers. It does not yet produce one internally coded orbit map over a
possibly nonstandard model of omega, and therefore does not construct
`RQOrbitPoolData`.
-/

namespace UltimateL.Sealing.Measure.OrbitAlgebra

universe u v w

/-- A set predicate on a type. We do not assume filter or measure axioms. -/
abbrev SetPredicate (alpha : Type u) := (alpha -> Prop) -> Prop

/-- Push a set predicate forward along a function, by inverse image. -/
def pushforward {alpha : Type u} {beta : Type v}
    (f : alpha -> beta) (mu : SetPredicate alpha) : SetPredicate beta :=
  fun B => mu (fun a => B (f a))

/-- Pushforwards compose in the same order as the underlying maps. -/
theorem pushforward_comp {alpha : Type u} {beta : Type v} {gamma : Type w}
    (f : alpha -> beta) (g : beta -> gamma) (mu : SetPredicate alpha) :
    pushforward g (pushforward f mu) = pushforward (Function.comp g f) mu := by
  rfl

/-- The n-fold iterate, oriented so that `orbitIter p (n+1) x` is
`orbitIter p n (p x)`. -/
def orbitIter {alpha : Type u} (p : alpha -> alpha) : Nat -> alpha -> alpha
  | 0, x => x
  | n + 1, x => orbitIter p n (p x)

/-- The length-n orbit word `(p^(n-1)(x), ..., p(x), x)`. -/
def orbitMap {alpha : Type u} (p : alpha -> alpha) :
    (n : Nat) -> alpha -> Fin n -> alpha
  | 0, _, i => Fin.elim0 i
  | n + 1, x, i => Fin.cases (orbitIter p n x) (orbitMap p n x) i

/-- Delete the last coordinate of a word of length n+1. -/
def prefixMap {alpha : Type u} (n : Nat) :
    (Fin (n + 1) -> alpha) -> (Fin n -> alpha) :=
  fun s i => s i.castSucc

/-- The prefix of the orbit word of length n+1 is the orbit word of
length n, evaluated at p(x). -/
theorem orbitMap_prefix {alpha : Type u} (p : alpha -> alpha) (n : Nat) (x : alpha) :
    prefixMap n (orbitMap p (n + 1) x) = orbitMap p n (p x) := by
  induction n with
  | zero =>
      funext i
      exact Fin.elim0 i
  | succ n ih =>
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · change orbitIter p (n + 1) x = orbitIter p n (p x)
        rfl
      · change orbitMap p (n + 1) x (Fin.castSucc j) =
          orbitMap p n (p x) j
        exact congrFun ih j

/-- The pushforward of a one-point set predicate to the finite orbit-word
space. -/
def orbitMeasure {alpha : Type u} (p : alpha -> alpha) (n : Nat)
    (mu : SetPredicate alpha) : SetPredicate (Fin n -> alpha) :=
  pushforward (orbitMap p n) mu

/-- Exact prefix consistency: pushing the length-(n+1) orbit predicate
through the prefix map is the same as first pushing the base predicate
through p and then taking its length-n orbit pushforward. -/
theorem orbitMeasure_prefix {alpha : Type u} (p : alpha -> alpha) (n : Nat)
    (mu : SetPredicate alpha) :
    pushforward (prefixMap n) (orbitMeasure p (n + 1) mu) =
      orbitMeasure p n (pushforward p mu) := by
  change pushforward (prefixMap n) (pushforward (orbitMap p (n + 1)) mu) =
    pushforward (orbitMap p n) (pushforward p mu)
  have hcomp :
      Function.comp (prefixMap n) (orbitMap p (n + 1)) = Function.comp (orbitMap p n) p := by
    funext x
    exact orbitMap_prefix p n x
  calc
    pushforward (prefixMap n) (pushforward (orbitMap p (n + 1)) mu) =
        pushforward (Function.comp (prefixMap n) (orbitMap p (n + 1))) mu :=
      pushforward_comp (orbitMap p (n + 1)) (prefixMap n) mu
    _ = pushforward (Function.comp (orbitMap p n) p) mu := by rw [hcomp]
    _ = pushforward (orbitMap p n) (pushforward p mu) :=
      (pushforward_comp p (orbitMap p n) mu).symm

/-- If the next one-point predicate pushes forward to the current one,
the associated finite-dimensional orbit predicates are exactly
prefix-compatible. -/
theorem orbitMeasure_coherent {alpha : Type u} (p : alpha -> alpha) (n : Nat)
    (mu0 mu1 : SetPredicate alpha)
    (step : pushforward p mu1 = mu0) :
    pushforward (prefixMap n) (orbitMeasure p (n + 1) mu1) =
      orbitMeasure p n mu0 := by
  rw [orbitMeasure_prefix, step]

end UltimateL.Sealing.Measure.OrbitAlgebra

namespace UltimateL.Sealing.Measure

open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal

universe u
variable {M : Structure.{u}}

/-- Every adjacent pair in a Steel label chain gives the exact
ultrafilter pushforward equation in the direction required by prefix
coherence: the later measure pushes forward to the earlier one. -/
theorem RQNodeData.chain_step_ed_pushforward
    {w R A T x : M.Domain}
    (Z : M.Models ZF)
    (d : RQNodeData (M := M) w R A T)
    (hx : M.mem x R)
    (chain : Nat -> NodeIndex (M := M) w)
    (step : forall k, Step (M := M) d.Q x
      (chain k).1 (chain (k + 1)).1) :
    forall k, Ed_push_d d.X d.X (d.measures (chain (k + 1)))
      d.p (d.measures (chain k)) := by
  intro k
  exact (d.projects x hx (chain k) (chain (k + 1)) (step k)).toEdPush
    Z (d.good (chain k)).1 (d.good (chain (k + 1))).1 d.projection

/-- The same conclusion holds across every standard finite distance:
composition of the projection maps yields a single internal graph whose
pushforward sends the later measure to the initial measure. -/
theorem RQNodeData.chain_iterated_ed_pushforward
    {w R A T x : M.Domain}
    (Z : M.Models ZF)
    (d : RQNodeData (M := M) w R A T)
    (hx : M.mem x R)
    (chain : Nat -> NodeIndex (M := M) w)
    (step : forall k, Step (M := M) d.Q x
      (chain k).1 (chain (k + 1)).1) :
    forall k, exists r, Fn0_d (M := M) d.X d.X r ∧
      Ed_push_d d.X d.X (d.measures (chain (k + 1))) r
        (d.measures (chain 0)) := by
  intro k
  obtain ⟨r, rf, project⟩ := RQNodeData.projects_iterate Z d hx chain step k
  exact ⟨r, rf, project.toEdPush Z (d.good (chain 0)).1
    (d.good (chain (k + 1))).1 rf⟩

end UltimateL.Sealing.Measure
