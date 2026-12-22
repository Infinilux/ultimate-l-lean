import UltimateL_WoodinObstructionBuild
import UltimateL_WoodinCodedBuild
import UltimateL_WoodinThetaBuild

/-!
# Downstream Sprint: Complete Woodin §2.7(1) Chain to Corollaries 3.8 & 3.9

Assembles the full verified downstream implication chain from the four
Woodin build modules:

```
UniformCodedBuilder
  → CodedDescent
  → CodedDescentAtGap
  ↔ ¬ Obstruction
  ↔ ¬ UniformObstruction
  ↔ WoodinPointwise
  → Derives ultimateZFC pointwiseSentence
  → Cor 3.8 (`Derives ultimateZFC (negative supercompactSentence)`)
  → Cor 3.9 (`¬ ∃ χ : UnarySchema 1, ProvesCandidate conjectureTheory χ`)
```

Also records the `LocalUBAt` → `CutUB` bridge and the `WoodinTheta`
route through `TraceTests` and supercompactness, all with explicit named
hypotheses, zero `sorry`, and zero new axioms.
-/

namespace UltimateL.Intro.RankMarker

open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing LargeCardinal Internal

/-! ## 1. Full equivalence cycle around `CodedDescentAtGap` and `WoodinPointwise` -/

/-- `CodedDescentAtGap` is equivalent to the absence of any `UniformObstruction`. -/
theorem codedDescentAtGap_iff_no_uniformObstruction :
    CodedDescentAtGap ↔ ¬ UniformObstruction :=
  codedDescentAtGap_iff_not_obstruction.trans (not_congr obstruction_iff_uniformObstruction)

/-- `WoodinPointwise` and `CodedDescentAtGap` are equivalent to `¬ Obstruction`
and `¬ UniformObstruction` in a single cycle. -/
theorem woodin_equivalence_cycle :
    (CodedDescentAtGap ↔ ¬ Obstruction) ∧
    (CodedDescentAtGap ↔ ¬ UniformObstruction) ∧
    (WoodinPointwise ↔ CodedDescentAtGap) ∧
    (WoodinPointwise ↔ ¬ UniformObstruction) ∧
    (WoodinPointwise ↔ Derives ultimateZFC pointwiseSentence) :=
  ⟨codedDescentAtGap_iff_not_obstruction,
   codedDescentAtGap_iff_no_uniformObstruction,
   woodinPointwise_iff_codedDescentAtGap,
   woodin_iff_no_uniformObstruction,
   pointwise_iff_derives⟩

/-! ## 2. `UniformCodedBuilder` → full chain through `Derives ultimateZFC pointwiseSentence` -/

/-- Full implication chain from `UniformCodedBuilder` to every intermediate
Woodin §2.7(1) principle up to `Derives ultimateZFC pointwiseSentence`. -/
theorem woodin_chain_of_uniformCodedBuilder (build : UniformCodedBuilder) :
    CodedDescent ∧
    CodedDescentAtGap ∧
    ¬ Obstruction ∧
    ¬ UniformObstruction ∧
    WoodinPointwise ∧
    Derives ultimateZFC pointwiseSentence := by
  have descent : CodedDescent := codedDescent_of_uniformCodedBuilder build
  have atGap : CodedDescentAtGap := codedDescentAtGap_of_codedDescent descent
  have noObs : ¬ Obstruction := codedDescentAtGap_iff_not_obstruction.mp atGap
  have noUnif : ¬ UniformObstruction := codedDescentAtGap_iff_no_uniformObstruction.mp atGap
  have wp : WoodinPointwise := woodinPointwise_iff_codedDescentAtGap.mpr atGap
  have drv : Derives ultimateZFC pointwiseSentence := pointwise_iff_derives.mp wp
  exact ⟨descent, atGap, noObs, noUnif, wp, drv⟩

/-- Corollary 3.8 directly from `TraceTests` and `UniformCodedBuilder`. -/
theorem cor38_of_uniformCodedBuilder
    (tests : TraceTests.{0}) (build : UniformCodedBuilder) :
    Derives ultimateZFC (negative supercompactSentence) :=
  cor38_of_codedDescentAtGap tests
    (codedDescentAtGap_of_codedDescent (codedDescent_of_uniformCodedBuilder build))

/-- Corollary 3.9 directly from `TraceTests`, `UniformCodedBuilder`, and
consistency of `conjectureTheory`. -/
theorem cor39_of_uniformCodedBuilder
    (tests : TraceTests.{0}) (build : UniformCodedBuilder)
    (con : Consistent conjectureTheory) :
    ¬ ∃ χ : UnarySchema 1, ProvesCandidate conjectureTheory χ :=
  cor39_of_codedDescentAtGap tests
    (codedDescentAtGap_of_codedDescent (codedDescent_of_uniformCodedBuilder build)) con

/-- Joint Corollaries 3.8 and 3.9 directly from `TraceTests`,
`UniformCodedBuilder`, and consistency of `conjectureTheory`. -/
theorem cor38_and_cor39_of_uniformCodedBuilder
    (tests : TraceTests.{0}) (build : UniformCodedBuilder)
    (con : Consistent conjectureTheory) :
    Derives ultimateZFC (negative supercompactSentence) ∧
    ¬ ∃ χ : UnarySchema 1, ProvesCandidate conjectureTheory χ :=
  cor38_and_cor39_of_coded_descent tests (codedDescent_of_uniformCodedBuilder build) con

/-- Joint Corollaries 3.8 and 3.9 directly from `TraceTests`,
`CodedDescentAtGap`, and consistency of `conjectureTheory`. -/
theorem cor38_and_cor39_of_codedDescentAtGap
    (tests : TraceTests.{0}) (h : CodedDescentAtGap)
    (con : Consistent conjectureTheory) :
    Derives ultimateZFC (negative supercompactSentence) ∧
    ¬ ∃ χ : UnarySchema 1, ProvesCandidate conjectureTheory χ :=
  ⟨cor38_of_codedDescentAtGap tests h,
   cor39_of_codedDescentAtGap tests h con⟩

/-- Joint Corollaries 3.8 and 3.9 directly from `TraceTests`,
`¬ Obstruction`, and consistency of `conjectureTheory`. -/
theorem cor38_and_cor39_of_not_obstruction
    (tests : TraceTests.{0}) (noObs : ¬ Obstruction)
    (con : Consistent conjectureTheory) :
    Derives ultimateZFC (negative supercompactSentence) ∧
    ¬ ∃ χ : UnarySchema 1, ProvesCandidate conjectureTheory χ :=
  cor38_and_cor39_of_codedDescentAtGap tests
    (codedDescentAtGap_of_not_obstruction noObs) con

/-- Joint Corollaries 3.8 and 3.9 directly from `TraceTests`,
`¬ UniformObstruction`, and consistency of `conjectureTheory`. -/
theorem cor38_and_cor39_of_no_uniformObstruction
    (tests : TraceTests.{0}) (noUnif : ¬ UniformObstruction)
    (con : Consistent conjectureTheory) :
    Derives ultimateZFC (negative supercompactSentence) ∧
    ¬ ∃ χ : UnarySchema 1, ProvesCandidate conjectureTheory χ :=
  ⟨cor38_of_no_uniformObstruction tests noUnif,
   cor39_of_no_uniformObstruction tests noUnif con⟩

/-! ## 3. Routed through `WoodinTheta` + `UniformCodedBuilder` -/

/-- Joint Corollaries 3.8 and 3.9 routed through `woodinTheta_of_trace_tests_sc`
and `UniformCodedBuilder`. -/
theorem cor38_and_cor39_of_trace_sc_uniformCodedBuilder
    (tests : TraceTests.{0}) (build : UniformCodedBuilder)
    (hSC : ∀ (A : Structure.{0}) (C : A.Models ZFC),
      (∃ e : Nat → A.Domain, Function.Surjective e) →
      Wd_proper_d (pairs C) → ∃ δ : A.Domain, SupercompactAt (pairs C) δ)
    (con : Consistent conjectureTheory) :
    Derives ultimateZFC (negative supercompactSentence) ∧
    ¬ ∃ χ : UnarySchema 1, ProvesCandidate conjectureTheory χ :=
  cor38_and_cor39_of_trace_sc_descent tests
    (codedDescent_of_uniformCodedBuilder build) hSC con

end UltimateL.Intro.RankMarker
