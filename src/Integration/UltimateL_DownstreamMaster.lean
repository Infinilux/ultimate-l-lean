import UltimateL_SteelEndToEndAudit
import UltimateL_WoodinObstructionBuild
import UltimateL_WoodinCodedBuild
import UltimateL_SteelWFMatching
import UltimateL_MatchingUB
import UltimateL_Woodin49
import UltimateL_TdGroundSound

/-!
# Unified Master Downstream Pipeline

Packages the entire paper pipeline (zero `sorry`, zero new axioms) from the
minimal isolated obligations all the way to:
- **Theorem 3.4**: `theorem34_full_wf` (unconditional on well-founded ground models)
  and `WFSteel`
- **Theorem 3.7**: `WFComparison` and `theorem37_wf`
- **Corollary 3.8**: `Derives ultimateZFC (negative supercompactSentence)`
- **Corollary 3.9**: `Consistent conjectureTheory → ¬ ∃ χ, ProvesCandidate conjectureTheory χ`

The ground measure bridge, matching UB, weak sealing, and trace tests are
discharged unconditionally in §2 (`groundMeasured_proved`, `matchingUB_proved`,
`wfWeak_proved`, `traceTests_proved`). The only remaining open inputs are
`ExtensionRepresentation` and gap-scoped coded descent, exposed as explicit
named hypothesis fields in `MinimalObligations` and `CodedBuilderObligations`.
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

/-! ## 2. Discharged Obligations and Minimal Named Hypothesis Records -/

/-- The ground-side measure bridge is discharged by
`UltimateL.Sealing.Measure.groundSound` via
`groundMeasuredBridge_iff_groundSound`. -/
theorem groundMeasured_proved : GroundMeasuredBridge.{0} :=
  UltimateL.Sealing.Measure.groundMeasuredBridge_iff_groundSound.mpr
    UltimateL.Sealing.Measure.groundSound

/-- The presentation-free matching UB condition is discharged by
`UltimateL.Sealing.matchingUB`. -/
theorem matchingUB_proved : MatchingUB.{0} :=
  UltimateL.Sealing.matchingUB

/-- The arbitrary countable-model trace tests are discharged by
`UltimateL.Intro.WeakCollapse.trace_tests`. -/
theorem traceTests_proved : TraceTests.{0} :=
  UltimateL.Intro.WeakCollapse.trace_tests

/-- Weak sealing for well-founded comparison follows from the `weak` field
of `UltimateL.Intro.WeakCollapse.trace_tests`, which already applies
without a well-foundedness hypothesis. -/
theorem wfWeak_proved : WFWeak.{0} :=
  fun c _ h w R Γ real good =>
    traceTests_proved.weak c h w R Γ real good

/-- The two remaining isolated obligations covering both the well-founded
branch (`Theorem 3.4` / `Theorem 3.7`) and the arbitrary countable-model
branch (`Corollary 3.8` / `Corollary 3.9`).

`GroundMeasuredBridge`, `MatchingUB`, `WFWeak`, and `TraceTests` are
discharged unconditionally by the theorems above. -/
structure MinimalObligations : Prop where
  /-- Generic-extension measure representation for countable towers. -/
  extensionRep : ExtensionRepresentation.{0}
  /-- Gap-scoped Woodin §2.7(1) descent (`↔ ¬ Obstruction ↔ WoodinPointwise`). -/
  codedDescentAtGap : CodedDescentAtGap

/-- Alternative two-field obligation record supplying `UniformCodedBuilder`,
which yields `CodedDescentAtGap` via `codedDescent_of_uniformCodedBuilder`
and `codedDescentAtGap_of_codedDescent`. -/
structure CodedBuilderObligations : Prop where
  /-- Generic-extension measure representation for countable towers. -/
  extensionRep : ExtensionRepresentation.{0}
  /-- Uniform coded builder yielding Woodin §2.7(1) descent. -/
  codedBuilder : UniformCodedBuilder

/-- Convert `CodedBuilderObligations` to `MinimalObligations` by deriving
gap-scoped descent from the uniform coded builder. -/
theorem CodedBuilderObligations.toMinimal (h : CodedBuilderObligations) :
    MinimalObligations :=
  { extensionRep := h.extensionRep
    codedDescentAtGap :=
      codedDescentAtGap_of_codedDescent
        (codedDescent_of_uniformCodedBuilder h.codedBuilder) }

/-- Extract the two remaining obligations from the audit record
`OpenHypotheses` (`UltimateL_SteelEndToEndAudit`). -/
theorem ofOpenHypotheses (h : OpenHypotheses) : MinimalObligations :=
  { extensionRep := h.extensionRep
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

/-- From the two remaining inputs `ExtensionRepresentation.{0}` and
`CodedDescentAtGap` bundled in `MinimalObligations`, deduce the entire
downstream suite.

- `WFFullSteel.{0}` (unconditional)
- `WFSteel.{0}` (Theorem 3.4 countable + full)
- `WFComparison.{0}` (Theorem 3.7)
- `WoodinPointwise` (Woodin §2.7(1))
- `Derives ultimateZFC (negative supercompactSentence)` (Corollary 3.8)
- `Consistent conjectureTheory → ¬ ∃ χ, ProvesCandidate conjectureTheory χ`
  (Corollary 3.9).

The ground measure bridge, matching UB, weak sealing, and trace tests
are supplied by the unconditional theorems in §2. -/
theorem MinimalObligations.all_main_results (h : MinimalObligations) :
    WFFullSteel.{0} ∧
    WFSteel.{0} ∧
    WFComparison.{0} ∧
    WoodinPointwise ∧
    Derives ultimateZFC (negative supercompactSentence) ∧
    (Consistent conjectureTheory →
      ¬ ∃ χ : UnarySchema 1, ProvesCandidate conjectureTheory χ) :=
  ⟨full_reverse_wf,
   master_wfSteel_of_ground_and_extension groundMeasured_proved h.extensionRep,
   master_wfComparison groundMeasured_proved h.extensionRep
     matchingUB_proved wfWeak_proved,
   woodinPointwise_iff_codedDescentAtGap.mpr h.codedDescentAtGap,
   master_cor38_of_gap traceTests_proved h.codedDescentAtGap,
   fun con => master_cor39_of_gap traceTests_proved h.codedDescentAtGap con⟩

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
#print axioms groundMeasured_proved
#print axioms matchingUB_proved
#print axioms traceTests_proved
#print axioms wfWeak_proved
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
