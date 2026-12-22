import UltimateL_SteelRQAdapter
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.MeasurePush
import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureOrdinalTower

/-!
# Exact projection bridge from Steel measures to RQ prefix projections

The Steel relation `Projects` says that every target-measure-one set has a
source-measure-one set mapped into it.  When both measures are maximal
filters, this is equivalent to the full ultrafilter pushforward equation
`Ed_push_d`.  On finite-word spaces, the upstream RQ theorem identifies
that equation with `Rq_project_at_d`.

This file proves those conversions and finite composition along a chain.
It does not yet construct the finite-orbit maps themselves.
-/

namespace UltimateL.Sealing.Measure

open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal

universe u
variable {M : Structure.{u}}

/-- A Steel projection between two maximal filters is the exact
ultrafilter pushforward relation.  The converse direction uses maximality
of the target filter to rule out the complement. -/
theorem Projects.toEdPush (Z : M.Models ZF)
    {X Y U V f : M.Domain}
    (target : FilterZF.Maximal_d (ℳ := M) X U)
    (source : FilterZF.Maximal_d (ℳ := M) Y V)
    (fn : Fn0_d (M := M) Y X f)
    (project : Projects (M := M) U V f) :
    Ed_push_d Y X V f U := by
  let I := kp_pair_l (ZF.modelsKP Z)
  obtain ⟨U', push, maximal'⟩ := ed_push_measure_l Z source fn
  obtainₛ P, power := ⟪𝒫(X)⟫ using I
  have same : ∀ A, M.mem A U ↔ M.mem A U' := by
    intro A
    by_cases sub : M.MemberSubset A X
    · constructor
      · intro hA
        obtain ⟨L, hL, hit⟩ := project A hA
        obtain ⟨B, pull⟩ := ed_pull_l Z Y f A
        have LB : M.MemberSubset L B := by
          intro x hx
          obtain ⟨y, hy, xy⟩ := hit x hx
          exact (pull x).mpr ⟨source.1.1 L hL x hx, y, hy, xy⟩
        have bV : M.mem B V :=
          source.1.2.2.1 L B hL LB (fun x hx => ((pull x).mp hx).1)
        exact (push A).mpr ⟨sub, B, bV, pull⟩
      · intro hA'
        apply Classical.byContradiction
        intro notA
        obtainₛ C, hc := ⟪z ∈ X | z ∉ A⟫ using I
        have cU : M.mem C U := by
          have decide := FilterZF.maximal_decides_d (ZF.modelsKP Z) power target sub hc
          exact decide.resolve_left notA
        obtain ⟨L, hL, hit⟩ := project C cU
        obtain ⟨_, B, bV, pull⟩ := (push A).mp hA'
        obtain ⟨K, hK, kL, kB⟩ := source.1.2.2.2 L B hL bV
        obtain ⟨x, hx⟩ := source.2.1 K hK
        obtain ⟨z, hz, xz⟩ := hit x (kL x hx)
        obtain ⟨_, y, hy, xy⟩ := (pull x).mp (kB x hx)
        have yz : y = z := unique_edge fn xy xz
        exact ((hc y).mp (yz ▸ hz)).2 hy
    · constructor
      · intro hA
        exact False.elim (sub (target.1.1 A hA))
      · intro hA'
        exact False.elim (sub ((push A).mp hA').1)
  have eq : U = U' := Z.1.eq_of_same_members U U' same
  rw [← eq] at push
  exact push

/-- The full pushforward equation immediately yields the one-sided
measure-one projection relation. -/
theorem Ed_push_d.toProjects {X Y U V f : M.Domain}
    (push : Ed_push_d Y X V f U) : Projects (M := M) U V f := by
  intro B hB
  obtain ⟨_, L, hL, pull⟩ := (push B).mp hB
  refine ⟨L, hL, fun x hx => ?_⟩
  obtain ⟨_, y, hy, xy⟩ := (pull x).mp hx
  exact ⟨y, hy, xy⟩

/-- Under maximality of both filters, the two formulations are equivalent. -/
theorem Projects.iffEdPush (Z : M.Models ZF)
    {X Y U V f : M.Domain}
    (target : FilterZF.Maximal_d (ℳ := M) X U)
    (source : FilterZF.Maximal_d (ℳ := M) Y V)
    (fn : Fn0_d (M := M) Y X f) :
    Projects (M := M) U V f ↔ Ed_push_d Y X V f U := by
  constructor
  · exact Projects.toEdPush Z target source fn
  · exact Ed_push_d.toProjects

/-- If the source and target are finite-word spaces and `t` is their
prefix map, a Steel projection is exactly the RQ projection test. -/
theorem Projects.toRqProjectAt (Z : M.Models ZF)
    {n m P X Y U V t : M.Domain}
    (short : Rq_words_d n P X) (long : Rq_words_d m P Y)
    (target : FilterZF.Maximal_d (ℳ := M) X U)
    (source : FilterZF.Maximal_d (ℳ := M) Y V)
    (fn : Fn0_d (M := M) Y X t)
    (hprefix : ∀ a b, Rd_entry_d (M := M) a b t ↔
      M.mem a Y ∧ M.mem b X ∧ M.MemberSubset b a)
    (project : Projects (M := M) U V t) :
    Rq_project_at_d P n m U V := by
  apply (rq_project_iff_push_l Z ((rq_words_l Z).mp short)
    ((rq_words_l Z).mp long) target.1 hprefix).mpr
  exact project.toEdPush Z target source fn

/-- On finite-word spaces, `Projects` and the RQ prefix condition are
interchangeable.  This is the exact adapter boundary needed by the RQ
candidate-tree lemmas. -/
theorem Projects.iffRqProjectAt (Z : M.Models ZF)
    {n m P X Y U V t : M.Domain}
    (short : Rq_words_d n P X) (long : Rq_words_d m P Y)
    (target : FilterZF.Maximal_d (ℳ := M) X U)
    (source : FilterZF.Maximal_d (ℳ := M) Y V)
    (fn : Fn0_d (M := M) Y X t)
    (hprefix : ∀ a b, Rd_entry_d (M := M) a b t ↔
      M.mem a Y ∧ M.mem b X ∧ M.MemberSubset b a) :
    Projects (M := M) U V t ↔ Rq_project_at_d P n m U V := by
  constructor
  · exact Projects.toRqProjectAt Z short long target source fn hprefix
  · intro rq
    have push : Ed_push_d Y X V t U :=
      (rq_project_iff_push_l Z ((rq_words_l Z).mp short)
        ((rq_words_l Z).mp long) target.1 hprefix).mp rq
    exact Ed_push_d.toProjects push

/-- Along an external infinite chain of one-step extensions, the
projection relation composes across every positive finite distance.  The
resulting graph is an actual function in the model, not an external
composition relation. -/
theorem RQNodeData.projects_iterate {w R A T x : M.Domain}
    (Z : M.Models ZF)
    (d : RQNodeData (M := M) w R A T)
    (hx : M.mem x R)
    (chain : Nat → NodeIndex (M := M) w)
    (step : ∀ k, Step (M := M) d.Q x
      (chain k).1 (chain (k + 1)).1) :
    ∀ k, ∃ r, Fn0_d (M := M) d.X d.X r ∧
      Projects (M := M) (d.measures (chain 0))
        (d.measures (chain (k + 1))) r := by
  intro k
  induction k with
  | zero =>
      exact ⟨d.p, d.projection,
        d.projects x hx (chain 0) (chain 1) (step 0)⟩
  | succ k ih =>
      obtain ⟨r, rf, first⟩ := ih
      obtain ⟨s, sf, composed, _⟩ := Projects.comp Z d.projection rf first
        (d.projects x hx (chain (k + 1)) (chain (k + 2)) (step (k + 1)))
      exact ⟨s, sf, composed⟩

end UltimateL.Sealing.Measure
