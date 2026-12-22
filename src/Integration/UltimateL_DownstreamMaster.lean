import UltimateL_SteelEndToEndAudit
import UltimateL_WoodinObstructionBuild
import UltimateL_WoodinCodedBuild
import UltimateL_SteelWFMatching

/-!
# Unified Master Downstream Pipeline

Packages the entire paper pipeline (zero `sorry`, zero new axioms) from the
minimal isolated obligations all the way to:
- **Theorem 3.4**: `theorem34_full_wf` (unconditional on well-founded ground models)
  and `WFSteel`
- **Theorem 3.7**: `WFComparison` and `theorem37_wf`
- **Corollary 3.8**: `Derives ultimateZFC (negative supercompactSentence)`
- **Corollary 3.9**: `Consistent conjectureTheory → ¬ ∃ χ, ProvesCandidate conjectureTheory χ`

All remaining open inputs are exposed as explicit named hypothesis fields in
`MinimalObligations` and `CodedBuilderObligations`.
-/
namespace UltimateL.DownstreamMaster

open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro UltimateL.Intro.RankMarker
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Audit

universe u

/-! ## 1. Exact Equivalences Among the Isolated Obligations -/

/-- Bundles all verified equivalences between the minimal isolated obligations:
- `GroundMeasuredBridge ↔ GroundTreeBaire ↔ GroundSound`
- `WFSteel ↔ WFCountableSteel` (since `full_reverse_wf` is proved)
- `WFMatching ↔ MatchingUB`
- `CodedDescentAtGap ↔ ¬ Obstruction ↔ ¬ UniformObstruction ↔ WoodinPointwise`. -/
theorem master_equivalences :
    (GroundMeasuredBridge.{u} ↔ GroundTreeBaire.{u}) ∧
    (GroundTreeBaire.{u} ↔ GroundSound.{u}) ∧
    (WFSteel.{u} ↔ WFCountableSteel.{u}) ∧
    (WFMatching.{u} ↔ MatchingUB.{u}) ∧
    (CodedDescentAtGap ↔ ¬ Obstruction) ∧
    (Obstruction ↔ UniformObstruction) ∧
    (WoodinPointwise ↔ CodedDescentAtGap) :=
  ⟨groundMeasuredBridge_iff_groundTreeBaire,
   groundSound_iff_groundTreeBaire.symm,
   wfSteel_iff_countable,
   wfMatching_iff_matchingUB,
   codedDescentAtGap_iff_not_obstruction,
   obstruction_iff_uniformObstruction,
   woodinPointwise_iff_codedDescentAtGap⟩

/-! ## 2. Minimal Named Hypothesis Records -/

/-- Minimal isolated obligations covering both the well-founded branch
(`Theorem 3.4` / `Theorem 3.7`) and the arbitrary countable-model branch
(`Corollary 3.8` / `Corollary 3.9`). -/
structure MinimalObligations : Prop where
  /-- Ground-side measure bridge (`↔ GroundTreeBaire ↔ GroundSound`). -/
  groundMeasured : GroundMeasuredBridge.{0}
  /-- Generic-extension measure representation for countable towers. -/
  extensionRep : ExtensionRepresentation.{0}
  /-- Presentation-free matching UB condition (`↔ WFMatching`). -/
  matchingUB : MatchingUB.{0}
  /-- Weak sealing input for well-founded comparison. -/
  wfWeak : WFWeak.{0}
  /-- Arbitrary countable-model trace tests needed for Corollaries 3.8 & 3.9. -/
  traceTests : TraceTests.{0}
  /-- Gap-scoped Woodin §2.7(1) descent (`↔ ¬ Obstruction ↔ WoodinPointwise`). -/
  codedDescentAtGap : CodedDescentAtGap

/-- Alternative obligation record supplying `UniformCodedBuilder` (and thus
`CodedDescent` via `codedDescent_of_uniformCodedBuilder`) instead of
`CodedDescentAtGap`. -/
structure CodedBuilderObligations : Prop where
  groundMeasured : GroundMeasuredBridge.{0}
  extensionRep : ExtensionRepresentation.{0}
  matchingUB : MatchingUB.{0}
  wfWeak : WFWeak.{0}
  traceTests : TraceTests.{0}
  codedBuilder : UniformCodedBuilder

/-- Convert `CodedBuilderObligations` to `MinimalObligations`. -/
theorem CodedBuilderObligations.toMinimal (h : CodedBuilderObligations) :
    MinimalObligations :=
  { groundMeasured := h.groundMeasured
    extensionRep := h.extensionRep
    matchingUB := h.matchingUB
    wfWeak := h.wfWeak
    traceTests := h.traceTests
    codedDescentAtGap :=
      codedDescentAtGap_of_codedDescent (codedDescent_of_uniformCodedBuilder h.codedBuilder) }

/-- Convert the audit record `OpenHypotheses` (`UltimateL_SteelEndToEndAudit`)
to `MinimalObligations`. -/
theorem ofOpenHypotheses (h : OpenHypotheses) : MinimalObligations :=
  { groundMeasured := h.groundMeasured
    extensionRep := h.extensionRep
    matchingUB := WFMatching.toMatchingUB h.wfMatching
    wfWeak := h.wfWeak
    traceTests := h.traceTests
    codedDescentAtGap := codedDescentAtGap_of_codedDescent h.codedDescent }

/-! ## 3. Theorem 3.4: Full-Tower Forced Sealing (Unconditional) & `WFSteel` -/

/-- Unconditional full-tower Theorem 3.4 on well-founded ground models. -/
theorem master_theorem34_full_wf {M : Structure.{u}} (C : M.Models ZFC)
    (wf : WellFounded M.mem) {w δ V P U R Γ : M.Domain}
    (sc : SupercompactAt (pairs C) δ) (pc : Wd_proper_d (pairs C))
    (rank : V_d (pairs C) δ V) (real : Baire_d (pairs C) w R)
    (good : TopGamma (M := M) w R Γ)
    (order : ∀ a b, Entry_d M a b U ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
    (car : Ft_carrier_d (pairs C) w V P) :
    TowerData C w δ P U V ∧ ForcedSealing C P U V Γ :=
  theorem34_full_wf C wf sc pc rank real good order car

/-- `WFSteel` from `GroundMeasuredBridge` and `ExtensionRepresentation`. -/
theorem master_wfSteel_of_ground_and_extension
    (gm : GroundMeasuredBridge.{u}) (ext : ExtensionRepresentation.{u}) :
    WFSteel.{u} :=
  wfSteel_of_groundMeasuredBridge_and_extension gm ext

/-- `WFSteel` from `WFCountableSteel` alone (using proved `full_reverse_wf`). -/
theorem master_wfSteel_of_countable (hc : WFCountableSteel.{u}) : WFSteel.{u} :=
  WFSteel.ofCountable hc

/-! ## 4. Theorem 3.7: `WFComparison` and Pointwise Trace -/

/-- `WFComparison` from `GroundMeasuredBridge`, `ExtensionRepresentation`,
`MatchingUB`, and `WFWeak`. -/
theorem master_wfComparison
    (gm : GroundMeasuredBridge.{u}) (ext : ExtensionRepresentation.{u})
    (m : MatchingUB.{u}) (weak : WFWeak.{u}) :
    WFComparison.{u} :=
  wfComparison_of_steel_and_matchingUB
    (wfSteel_of_groundMeasuredBridge_and_extension gm ext) m weak

/-- `WFComparison` from `TraceTests` directly. -/
theorem master_wfComparison_of_traceTests (tests : TraceTests.{u}) :
    WFComparison.{u} :=
  tests.toWFComparison

/-- Theorem 3.7 conclusion on any well-founded model from the four minimal
well-founded obligations. -/
theorem master_theorem37_wf {M : Structure.{u}} (CM : M.Models ZFC)
    (wf : WellFounded M.mem)
    (gm : GroundMeasuredBridge.{u}) (ext : ExtensionRepresentation.{u})
    (m : MatchingUB.{u}) (weak : WFWeak.{u})
    {δ : M.Domain} (sc : SupercompactAt (pairs CM) δ) (pc : Wd_proper_d (pairs CM))
    {w R Γ : M.Domain} (real : Baire_d (pairs CM) w R)
    (good : TopGamma (M := M) w R Γ) : Trace R Γ :=
  theorem37_wf CM wf (master_wfComparison gm ext m weak) sc pc real good

/-! ## 5. Corollaries 3.8 & 3.9 -/

/-- Corollary 3.8 from `TraceTests.{0}` and `CodedDescentAtGap`. -/
theorem master_cor38_of_gap (tests : TraceTests.{0}) (gap : CodedDescentAtGap) :
    Derives ultimateZFC (negative supercompactSentence) :=
  cor38_of_codedDescentAtGap tests gap

/-- Corollary 3.9 from `TraceTests.{0}`, `CodedDescentAtGap`, and consistency
of `conjectureTheory`. -/
theorem master_cor39_of_gap (tests : TraceTests.{0}) (gap : CodedDescentAtGap)
    (con : Consistent conjectureTheory) :
    ¬ ∃ χ : UnarySchema 1, ProvesCandidate conjectureTheory χ :=
  cor39_of_codedDescentAtGap tests gap con

/-- Corollary 3.8 from `TraceTests.{0}` and `UniformCodedBuilder`. -/
theorem master_cor38_of_builder (tests : TraceTests.{0}) (build : UniformCodedBuilder) :
    Derives ultimateZFC (negative supercompactSentence) :=
  cor38_of_traceTests_and_codedDescent tests (codedDescent_of_uniformCodedBuilder build)

/-- Corollary 3.9 from `TraceTests.{0}`, `UniformCodedBuilder`, and consistency
of `conjectureTheory`. -/
theorem master_cor39_of_builder (tests : TraceTests.{0}) (build : UniformCodedBuilder)
    (con : Consistent conjectureTheory) :
    ¬ ∃ χ : UnarySchema 1, ProvesCandidate conjectureTheory χ :=
  cor39_of_traceTests_and_codedDescent tests (codedDescent_of_uniformCodedBuilder build) con

/-! ## 6. Unified Master Conclusions -/

/-- From `MinimalObligations`, deduce the entire downstream suite:
- `WFFullSteel.{0}` (unconditional)
- `WFSteel.{0}` (Theorem 3.4 countable + full)
- `WFComparison.{0}` (Theorem 3.7)
- `WoodinPointwise` (Woodin §2.7(1))
- `Derives ultimateZFC (negative supercompactSentence)` (Corollary 3.8)
- `Consistent conjectureTheory → ¬ ∃ χ, ProvesCandidate conjectureTheory χ` (Corollary 3.9). -/
theorem MinimalObligations.all_main_results (h : MinimalObligations) :
    WFFullSteel.{0} ∧
    WFSteel.{0} ∧
    WFComparison.{0} ∧
    WoodinPointwise ∧
    Derives ultimateZFC (negative supercompactSentence) ∧
    (Consistent conjectureTheory →
      ¬ ∃ χ : UnarySchema 1, ProvesCandidate conjectureTheory χ) :=
  ⟨full_reverse_wf,
   master_wfSteel_of_ground_and_extension h.groundMeasured h.extensionRep,
   master_wfComparison h.groundMeasured h.extensionRep h.matchingUB h.wfWeak,
   woodinPointwise_iff_codedDescentAtGap.mpr h.codedDescentAtGap,
   master_cor38_of_gap h.traceTests h.codedDescentAtGap,
   fun con => master_cor39_of_gap h.traceTests h.codedDescentAtGap con⟩

/-- Same master conclusion starting from `CodedBuilderObligations`. -/
theorem CodedBuilderObligations.all_main_results (h : CodedBuilderObligations) :
    WFFullSteel.{0} ∧
    WFSteel.{0} ∧
    WFComparison.{0} ∧
    WoodinPointwise ∧
    Derives ultimateZFC (negative supercompactSentence) ∧
    (Consistent conjectureTheory →
      ¬ ∃ χ : UnarySchema 1, ProvesCandidate conjectureTheory χ) :=
  h.toMinimal.all_main_results

#print axioms master_equivalences
#print axioms master_theorem34_full_wf
#print axioms master_wfSteel_of_ground_and_extension
#print axioms master_wfSteel_of_countable
#print axioms master_wfComparison
#print axioms master_wfComparison_of_traceTests
#print axioms master_theorem37_wf
#print axioms master_cor38_of_gap
#print axioms master_cor39_of_gap
#print axioms master_cor38_of_builder
#print axioms master_cor39_of_builder
#print axioms MinimalObligations.all_main_results
#print axioms CodedBuilderObligations.all_main_results
end UltimateL.DownstreamMaster
