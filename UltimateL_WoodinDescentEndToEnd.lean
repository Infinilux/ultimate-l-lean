import UltimateL_WoodinBridge
import UltimateL_WoodinSealing

/-!
# End-to-end bridge: `CodedDescent` + `TraceTests` → Corollaries 3.8 & 3.9

Factors `pointwise_of_coded_descent` through `no_obstruction_of_coded_descent`
and `woodinPointwise_of_coded_descent`, and connects directly to
`cor38_of_pointwise` / `cor39_of_pointwise` (bypassing `WoodinTheta` via
`Wadge.trace_theta`). Conditional `cor38_of_capture` / `cor39_of_capture`
variants are included for completeness.

No external well-foundedness or standard-ω assumption is introduced.
-/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing LargeCardinal Internal

/-- Eliminate any `Obstruction` from `CodedDescent`, splitting on internal
constructibility (`capture_constructible` vs `CodedWitness.capture`). -/
theorem no_obstruction_of_coded_descent (descent : CodedDescent) :
    ¬ Obstruction := by
  rintro ⟨V, C, cnt, u, w, R, A, S, hr, sub, ub, t, d, k, uk,
    v, r, g, real, good, x, hx, out, od, no⟩
  apply no
  apply (capture_iff_od _ real hx).mp
  by_cases con : L_d (M := d.model _) x
  · exact capture_constructible _ good con
  · exact (descent V C cnt u w R A S hr sub ub t d k uk v r real x hx con out od).capture
      _ _ _ real good hx

/-- Standalone `CodedDescent → WoodinPointwise` bridge via
`woodin_iff_no_obstruction`. -/
theorem woodinPointwise_of_coded_descent (descent : CodedDescent) :
    WoodinPointwise :=
  woodin_iff_no_obstruction.mpr (no_obstruction_of_coded_descent descent)

/-- Factored proof of `Derives ultimateZFC pointwiseSentence` from `CodedDescent`. -/
theorem pointwise_of_coded_descent_factored (descent : CodedDescent) :
    Derives ultimateZFC pointwiseSentence :=
  pointwise_iff_derives.mp (woodinPointwise_of_coded_descent descent)

/-- Any `Gap` counterexample is automatically nonconstructible in the cut,
since `capture_constructible` captures every `L_d` real. -/
theorem gap_not_constructible {V : Structure.{0}} (C : V.Models ZFC)
    {R A S : V.Domain} (s : Seed (M := V) A R S)
    (d : RankCut (ZFC.models_zf_l (relativeHOD_zfc (ZFC.models_zf_l C) s.transitive)))
    (k : (d.model _).Models ZFC) (gap : Gap C s d k) :
    ∃ v r g, Baire_d (pairs k) v r ∧ TopGamma (M := d.model _) v r g ∧
      ∃ x, (d.model _).mem x r ∧ ¬ L_d (M := d.model _) x ∧
        V.mem x.val.val.val R ∧
        Od_d (M := relativeModel (ZFC.models_zf_l C) S) x.val.val ∧
        ¬ ODCapture (ZFC.models_zf_l k) r g x := by
  obtain ⟨v, r, g, hr, hg, x, hx, out, od, no⟩ := gap
  refine ⟨v, r, g, hr, hg, x, hx, ?_, out, od, no⟩
  intro hL
  exact no ((capture_iff_od _ hr hx).mp (capture_constructible _ hg hL))

/-- Corollary 3.8 directly from `TraceTests` and `CodedDescent`.
Does not require `WoodinTheta`; uses `Wadge.trace_theta` inside `cor38_of_pointwise`. -/
theorem cor38_of_coded_descent (tests : TraceTests.{0}) (descent : CodedDescent) :
    Derives ultimateZFC (negative supercompactSentence) :=
  cor38_of_pointwise tests.inputs (woodinPointwise_of_coded_descent descent)

/-- Corollary 3.9 directly from `TraceTests`, `CodedDescent`, and consistency
of `conjectureTheory`. Does not require `WoodinTheta`. -/
theorem cor39_of_coded_descent (tests : TraceTests.{0}) (descent : CodedDescent)
    (con : Consistent conjectureTheory) :
    ¬ ∃ χ : UnarySchema 1, ProvesCandidate conjectureTheory χ :=
  cor39_of_pointwise tests.inputs (woodinPointwise_of_coded_descent descent) con

/-- Alternative Corollary 3.8 routed through `cor38_of_capture` when an
explicit `WoodinTheta` hypothesis is supplied. -/
theorem cor38_of_coded_descent_theta (tests : TraceTests.{0})
    (descent : CodedDescent) (cmp : WoodinTheta) :
    Derives ultimateZFC (negative supercompactSentence) :=
  cor38_of_capture tests.inputs (woodinPointwise_of_coded_descent descent) cmp

/-- Alternative Corollary 3.9 routed through `cor39_of_capture` when an
explicit `WoodinTheta` hypothesis is supplied. -/
theorem cor39_of_coded_descent_theta (tests : TraceTests.{0})
    (descent : CodedDescent) (cmp : WoodinTheta)
    (con : Consistent conjectureTheory) :
    ¬ ∃ χ : UnarySchema 1, ProvesCandidate conjectureTheory χ :=
  cor39_of_capture tests.inputs (woodinPointwise_of_coded_descent descent) cmp con

end UltimateL.Intro.RankMarker
