import UltimateL_SteelExtensionHelpers
import UltimateL_SteelWFBridge
import UltimateL_WoodinDescentEndToEnd
import UltimateL_SteelMeasuredBridge

/-!
# End-to-End Dependency Audit: Steel Measures → `WFSteel` → `TraceTests.{0}` → Corollaries 3.8 & 3.9

Unifies the verified theorem graph across the four Steel/Woodin bridge modules
without introducing any `sorry`, new axioms, or unverified assumptions:

1. **Ground measure equivalences (`UltimateL_SteelMeasuredBridge` + `UltimateL_SteelGroundSound`)**:
   `GroundMeasuredBridge.{u} ↔ GroundTreeBaire.{u} ↔ GroundSound.{u}`.
2. **Well-founded Steel & comparison branch (`UltimateL_SteelExtensionHelpers` + `UltimateL_SteelWFBridge`)**:
   * `GroundMeasuredBridge.{u} + ExtensionRepresentation.{u} → WFSteel.{u}`
   * `GroundMeasuredBridge.{u} + ExtensionRepresentation.{u} + WFMatching.{u} + WFWeak.{u} → WFComparison.{u}`
   * `theorem37_wf` directly from those four inputs.
   * Alternative route: `CountableTowerTreeSelection.{u} → CountableTowerLocalTrees.{u} → WFSteel.{u}`.
3. **Arbitrary countable-model branch (`UltimateL_SteelWFBridge` + `UltimateL_WoodinDescentEndToEnd`)**:
   * `TraceTests.{u} → WFComparison.{u}` (forgetting well-foundedness).
   * `CodedDescent → WoodinPointwise`.
   * `TraceTests.{0} + CodedDescent → Corollary 3.8 & Corollary 3.9` (without `WoodinTheta`).
4. **Packaged audit record (`EndToEndAudit.{u}`)**:
   Connects the full graph in one proposition while keeping the exact boundary
   explicit: `WFComparison.{0}` covers only well-founded countable models, whereas
   Corollaries 3.8 & 3.9 require `TraceTests.{0}` (arbitrary countable models)
   together with `CodedDescent`.
-/

namespace UltimateL.Sealing.Audit

open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro UltimateL.Intro.RankMarker
open UltimateL.Sealing UltimateL.Sealing.Measure

universe u

section GroundAndWFSteel

/-- Full equivalence chain for the ground-model side of Steel's criterion. -/
theorem ground_measured_iff_treeBaire_iff_sound :
    (GroundMeasuredBridge.{u} ↔ GroundTreeBaire.{u}) ∧
    (GroundTreeBaire.{u} ↔ GroundSound.{u}) ∧
    (GroundMeasuredBridge.{u} ↔ GroundSound.{u}) :=
  ⟨groundMeasuredBridge_iff_groundTreeBaire,
   groundSound_iff_groundTreeBaire.symm,
   groundMeasuredBridge_iff_groundSound⟩

/-- `WFSteel` from `GroundMeasuredBridge` and `ExtensionRepresentation`. -/
theorem wfSteel_of_groundMeasuredBridge_and_extension
    (gm : GroundMeasuredBridge.{u})
    (ext : ExtensionRepresentation.{u}) :
    WFSteel.{u} :=
  steel_of_systems (groundSound_of_measuredBridge gm) ext

/-- `WFSteel` from `GroundTreeBaire` and `ExtensionRepresentation`. -/
theorem wfSteel_of_groundTreeBaire_and_extension'
    (gtb : GroundTreeBaire.{u})
    (ext : ExtensionRepresentation.{u}) :
    WFSteel.{u} :=
  wfSteel_of_groundTreeBaire_and_extension gtb ext

/-- `WFSteel` from `CountableTowerTreeSelection`, factored through `CountableTowerLocalTrees`. -/
theorem wfSteel_of_selection_via_localTrees
    (sel : CountableTowerTreeSelection.{u}) :
    WFSteel.{u} :=
  wfSteel_of_localTrees (countable_localTrees_of_selection sel)

/-- `WFComparison` from `GroundMeasuredBridge`, `ExtensionRepresentation`,
`WFMatching`, and `WFWeak`. -/
theorem wfComparison_of_measuredBridge
    (gm : GroundMeasuredBridge.{u})
    (ext : ExtensionRepresentation.{u})
    (matching : WFMatching.{u})
    (weak : WFWeak.{u}) :
    WFComparison.{u} :=
  WFComparison.ofSteel (wfSteel_of_groundMeasuredBridge_and_extension gm ext) matching weak

/-- `WFComparison` from `GroundSound`, `ExtensionRepresentation`,
`WFMatching`, and `WFWeak`. -/
theorem wfComparison_of_groundSound
    (sound : GroundSound.{u})
    (ext : ExtensionRepresentation.{u})
    (matching : WFMatching.{u})
    (weak : WFWeak.{u}) :
    WFComparison.{u} :=
  WFComparison.ofSteel (steel_of_systems sound ext) matching weak

/-- `WFComparison` from `GroundTreeBaire`, `ExtensionRepresentation`,
`WFMatching`, and `WFWeak`. -/
theorem wfComparison_of_groundTreeBaire
    (gtb : GroundTreeBaire.{u})
    (ext : ExtensionRepresentation.{u})
    (matching : WFMatching.{u})
    (weak : WFWeak.{u}) :
    WFComparison.{u} :=
  WFComparison.ofSteel (wfSteel_of_groundTreeBaire_and_extension gtb ext) matching weak

/-- `WFComparison` from `CountableTowerTreeSelection`, `WFMatching`, and `WFWeak`. -/
theorem wfComparison_of_selection
    (sel : CountableTowerTreeSelection.{u})
    (matching : WFMatching.{u})
    (weak : WFWeak.{u}) :
    WFComparison.{u} :=
  WFComparison.ofSteel (wfSteel_of_selection_via_localTrees sel) matching weak

/-- Direct Theorem 3.7 conclusion (well-founded countable model) from
`GroundMeasuredBridge`, `ExtensionRepresentation`, `WFMatching`, and `WFWeak`. -/
theorem theorem37_wf_of_measuredBridge {M : Structure.{u}} (CM : M.Models ZFC)
    (wf : WellFounded M.mem)
    (gm : GroundMeasuredBridge.{u})
    (ext : ExtensionRepresentation.{u})
    (matching : WFMatching.{u})
    (weak : WFWeak.{u})
    {δ : M.Domain} (sc : SupercompactAt (pairs CM) δ) (pc : Wd_proper_d (pairs CM))
    {w R Γ : M.Domain} (real : Baire_d (pairs CM) w R)
    (good : TopGamma (M := M) w R Γ) : Trace R Γ :=
  theorem37_wf_of_steel CM wf
    (wfSteel_of_groundMeasuredBridge_and_extension gm ext)
    matching weak sc pc real good

/-- Direct Theorem 3.7 conclusion (well-founded countable model) from
`GroundSound`, `ExtensionRepresentation`, `WFMatching`, and `WFWeak`. -/
theorem theorem37_wf_of_groundSound {M : Structure.{u}} (CM : M.Models ZFC)
    (wf : WellFounded M.mem)
    (sound : GroundSound.{u})
    (ext : ExtensionRepresentation.{u})
    (matching : WFMatching.{u})
    (weak : WFWeak.{u})
    {δ : M.Domain} (sc : SupercompactAt (pairs CM) δ) (pc : Wd_proper_d (pairs CM))
    {w R Γ : M.Domain} (real : Baire_d (pairs CM) w R)
    (good : TopGamma (M := M) w R Γ) : Trace R Γ :=
  theorem37_wf_of_steel CM wf (steel_of_systems sound ext) matching weak sc pc real good

end GroundAndWFSteel

section Corollaries

/-- Corollary 3.8 routed through `cor38_of_traceTests` and `woodinPointwise_of_coded_descent`. -/
theorem cor38_of_traceTests_and_codedDescent
    (tests : TraceTests.{0}) (descent : CodedDescent) :
    Derives ultimateZFC (negative supercompactSentence) :=
  cor38_of_traceTests tests (woodinPointwise_of_coded_descent descent)

/-- Corollary 3.9 routed through `cor39_of_traceTests` and `woodinPointwise_of_coded_descent`. -/
theorem cor39_of_traceTests_and_codedDescent
    (tests : TraceTests.{0}) (descent : CodedDescent)
    (con : Consistent conjectureTheory) :
    ¬ ∃ χ : UnarySchema 1, ProvesCandidate conjectureTheory χ :=
  cor39_of_traceTests tests (woodinPointwise_of_coded_descent descent) con

/-- Both Corollaries 3.8 & 3.9 from `TraceTests.{0}` and `CodedDescent`. -/
theorem cor38_and_cor39_of_traceTests_and_codedDescent
    (tests : TraceTests.{0}) (descent : CodedDescent) :
    Derives ultimateZFC (negative supercompactSentence) ∧
    (Consistent conjectureTheory →
      ¬ ∃ χ : UnarySchema 1, ProvesCandidate conjectureTheory χ) :=
  ⟨cor38_of_coded_descent tests descent,
   fun con => cor39_of_coded_descent tests descent con⟩

/-- Bundled audit theorem tying every verified link together in one signature:
1. `GroundMeasuredBridge ↔ GroundTreeBaire ↔ GroundSound`,
2. `GroundMeasuredBridge + ExtensionRepresentation → WFSteel` (and `WFComparison` with
   `WFMatching` and `WFWeak`),
3. `CountableTowerTreeSelection → CountableTowerLocalTrees → WFSteel`,
4. `TraceTests.{0} → WFComparison.{0}`,
5. `CodedDescent → WoodinPointwise`,
6. `TraceTests.{0} + CodedDescent → Corollary 3.8 & Corollary 3.9`. -/
theorem end_to_end_dependency_graph :
    (GroundMeasuredBridge.{0} ↔ GroundTreeBaire.{0}) ∧
    (GroundTreeBaire.{0} ↔ GroundSound.{0}) ∧
    (GroundMeasuredBridge.{0} → ExtensionRepresentation.{0} → WFSteel.{0}) ∧
    (GroundMeasuredBridge.{0} → ExtensionRepresentation.{0} →
      WFMatching.{0} → WFWeak.{0} → WFComparison.{0}) ∧
    (CountableTowerTreeSelection.{0} → CountableTowerLocalTrees.{0} → WFSteel.{0}) ∧
    (TraceTests.{0} → WFComparison.{0}) ∧
    (CodedDescent → WoodinPointwise) ∧
    (TraceTests.{0} → CodedDescent →
      Derives ultimateZFC (negative supercompactSentence) ∧
      (Consistent conjectureTheory →
        ¬ ∃ χ : UnarySchema 1, ProvesCandidate conjectureTheory χ)) :=
  ⟨groundMeasuredBridge_iff_groundTreeBaire,
   groundSound_iff_groundTreeBaire.symm,
   wfSteel_of_groundMeasuredBridge_and_extension,
   wfComparison_of_measuredBridge,
   fun _ hlt => wfSteel_of_localTrees hlt,
   TraceTests.toWFComparison,
   woodinPointwise_of_coded_descent,
   cor38_and_cor39_of_traceTests_and_codedDescent⟩

/-- Convenience record holding all currently open global hypotheses needed to
derive both the well-founded comparison statement and Corollaries 3.8 & 3.9. -/
structure OpenHypotheses : Prop where
  groundMeasured : GroundMeasuredBridge.{0}
  extensionRep : ExtensionRepresentation.{0}
  wfMatching : WFMatching.{0}
  wfWeak : WFWeak.{0}
  traceTests : TraceTests.{0}
  codedDescent : CodedDescent

/-- From `OpenHypotheses`, deduce `WFSteel.{0}`, `WFComparison.{0}`,
`WoodinPointwise`, Corollary 3.8, and Corollary 3.9 in one theorem. -/
theorem OpenHypotheses.conclusions (h : OpenHypotheses) :
    WFSteel.{0} ∧
    WFComparison.{0} ∧
    WoodinPointwise ∧
    Derives ultimateZFC (negative supercompactSentence) ∧
    (Consistent conjectureTheory →
      ¬ ∃ χ : UnarySchema 1, ProvesCandidate conjectureTheory χ) :=
  ⟨wfSteel_of_groundMeasuredBridge_and_extension h.groundMeasured h.extensionRep,
   wfComparison_of_measuredBridge h.groundMeasured h.extensionRep h.wfMatching h.wfWeak,
   woodinPointwise_of_coded_descent h.codedDescent,
   cor38_of_coded_descent h.traceTests h.codedDescent,
   fun con => cor39_of_coded_descent h.traceTests h.codedDescent con⟩

/-- Alternative Corollary 3.8 & 3.9 conclusions when `TraceTests.{0}` is supplied
via the explicit `WoodinTheta` route (`cor38_of_coded_descent_theta` /
`cor39_of_coded_descent_theta`). -/
theorem cor38_and_cor39_of_codedDescent_theta
    (tests : TraceTests.{0}) (descent : CodedDescent) (cmp : WoodinTheta) :
    Derives ultimateZFC (negative supercompactSentence) ∧
    (Consistent conjectureTheory →
      ¬ ∃ χ : UnarySchema 1, ProvesCandidate conjectureTheory χ) :=
  ⟨cor38_of_coded_descent_theta tests descent cmp,
   fun con => cor39_of_coded_descent_theta tests descent cmp con⟩

end Corollaries

end UltimateL.Sealing.Audit
