import UltimateL_SteelExtRepBuild
import UltimateL_SteelExtensionHelpers
import UltimateL_SteelMeasuredSound
import UltimateL_SteelAssembly

/-!
# Downstream Chain: `GroundSound + TaggedExtensionMeasures → ExtensionRepresentation → WFSteel`

Connects the ground-model soundness interface (`GroundSound`,
`MeasuredComplementLift`, `RQOrbitPoolData`, `GroundTreeBaire`) with the
extension-side tagged-layer representation (`TaggedExtensionMeasures`,
`ExtensionRepresentation`) to derive `WFSteel.{u}` and its countable-tower
reverse-inclusion component, while isolating every remaining external input
as an explicit named hypothesis.

All theorems are proved without `sorry` and without new axioms.
-/

namespace UltimateL.Sealing.Measure

open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
open UltimateL.Intro

universe u

section CoreChain

/-- Minimal remaining external hypotheses for the
`GroundSound + TaggedExtensionMeasures → ExtensionRepresentation → WFSteel`
pipeline. -/
structure DownstreamExtRepHypotheses : Prop where
  /-- Ground-model soundness of Steel's criterion. -/
  groundSound : GroundSound.{u}
  /-- Extension-side coded measure family on the canonical tagged support `(X, p, Q)`. -/
  taggedMeasures : TaggedExtensionMeasures.{u}

/-- Unconditional reduction `TaggedExtensionMeasures → ExtensionRepresentation`,
discharging the ground tagged-layer support `(X, p)` and tower bijection `Q`. -/
theorem DownstreamExtRepHypotheses.toExtensionRepresentation
    (h : DownstreamExtRepHypotheses.{u}) :
    ExtensionRepresentation.{u} :=
  extensionRepresentation_of_tagged_measures h.taggedMeasures

/-- Equivalent ground-model formulation `GroundTreeBaire` extracted from `GroundSound`. -/
theorem DownstreamExtRepHypotheses.toGroundTreeBaire
    (h : DownstreamExtRepHypotheses.{u}) :
    GroundTreeBaire.{u} :=
  groundSound_iff_groundTreeBaire.mp h.groundSound

/-- End-to-end derivation of `WFSteel` from `GroundSound` and
`TaggedExtensionMeasures` via `ExtensionRepresentation`. -/
theorem wfSteel_of_groundSound_and_taggedMeasures
    (sound : GroundSound.{u})
    (tm : TaggedExtensionMeasures.{u}) :
    WFSteel.{u} :=
  steel_of_systems sound (extensionRepresentation_of_tagged_measures tm)

/-- `DownstreamExtRepHypotheses` implies `WFSteel`. -/
theorem DownstreamExtRepHypotheses.toWFSteel
    (h : DownstreamExtRepHypotheses.{u}) :
    WFSteel.{u} :=
  wfSteel_of_groundSound_and_taggedMeasures h.groundSound h.taggedMeasures

/-- Packaged conjunction witnessing every intermediate node of the chain:
`GroundSound`, `GroundTreeBaire`, `ExtensionRepresentation`, and `WFSteel`. -/
theorem chain_of_groundSound_and_taggedMeasures
    (sound : GroundSound.{u})
    (tm : TaggedExtensionMeasures.{u}) :
    GroundSound.{u} ∧
    GroundTreeBaire.{u} ∧
    ExtensionRepresentation.{u} ∧
    WFSteel.{u} :=
  ⟨sound,
   groundSound_iff_groundTreeBaire.mp sound,
   extensionRepresentation_of_tagged_measures tm,
   wfSteel_of_groundSound_and_taggedMeasures sound tm⟩

end CoreChain

section MeasuredLiftChain

/-- Finer-grained external hypotheses replacing `GroundSound` with the
per-forcing `MeasuredComplementLift` bundle (combining `RQNodeData`,
`RQOrbitPoolData`, `RQGroundComplement`, and `GroundPair` / `QComplements`). -/
structure DownstreamMeasuredExtRepHypotheses : Prop where
  /-- Per-forcing measured complement lift for every ground Baire real set. -/
  lift : ∀ (c : Context.{u}), WellFounded c.M.mem → ∀ R,
    Baire_d (pairs c.C) c.w R →
    ∀ A, c.M.MemberSubset A R →
      (∀ T, Nonempty (RQNodeData (M := c.M) c.w R A T)) →
      ∀ B U, Cond_order_d c.M B U B →
        Nonempty (MeasuredComplementLift c.C c.w R A B U)
  /-- Extension-side coded measure family on the canonical tagged support `(X, p, Q)`. -/
  taggedMeasures : TaggedExtensionMeasures.{u}

/-- `DownstreamMeasuredExtRepHypotheses` implies `GroundSound`. -/
theorem DownstreamMeasuredExtRepHypotheses.toGroundSound
    (h : DownstreamMeasuredExtRepHypotheses.{u}) :
    GroundSound.{u} :=
  groundSound_of_measured_complement_lift h.lift

/-- `DownstreamMeasuredExtRepHypotheses` implies `ExtensionRepresentation`. -/
theorem DownstreamMeasuredExtRepHypotheses.toExtensionRepresentation
    (h : DownstreamMeasuredExtRepHypotheses.{u}) :
    ExtensionRepresentation.{u} :=
  extensionRepresentation_of_tagged_measures h.taggedMeasures

/-- `DownstreamMeasuredExtRepHypotheses` refines `DownstreamExtRepHypotheses`. -/
theorem DownstreamMeasuredExtRepHypotheses.toDownstreamExtRepHypotheses
    (h : DownstreamMeasuredExtRepHypotheses.{u}) :
    DownstreamExtRepHypotheses.{u} :=
  ⟨h.toGroundSound, h.taggedMeasures⟩

/-- End-to-end derivation of `WFSteel` from `MeasuredComplementLift` and
`TaggedExtensionMeasures`. -/
theorem wfSteel_of_measuredComplementLift_and_taggedMeasures
    (lift : ∀ (c : Context.{u}), WellFounded c.M.mem → ∀ R,
      Baire_d (pairs c.C) c.w R →
      ∀ A, c.M.MemberSubset A R →
        (∀ T, Nonempty (RQNodeData (M := c.M) c.w R A T)) →
        ∀ B U, Cond_order_d c.M B U B →
          Nonempty (MeasuredComplementLift c.C c.w R A B U))
    (tm : TaggedExtensionMeasures.{u}) :
    WFSteel.{u} :=
  wfSteel_of_groundSound_and_taggedMeasures
    (groundSound_of_measured_complement_lift lift) tm

/-- `DownstreamMeasuredExtRepHypotheses` implies `WFSteel`. -/
theorem DownstreamMeasuredExtRepHypotheses.toWFSteel
    (h : DownstreamMeasuredExtRepHypotheses.{u}) :
    WFSteel.{u} :=
  wfSteel_of_measuredComplementLift_and_taggedMeasures h.lift h.taggedMeasures

/-- End-to-end derivation of `WFSteel` directly from the streamlined pool +
measured-bridge hypothesis (`groundSound_of_pool_and_measured_bridge`) and
`TaggedExtensionMeasures`. -/
theorem wfSteel_of_poolBridge_and_taggedMeasures
    (build : ∀ (c : Context.{u}), WellFounded c.M.mem → ∀ R,
      Baire_d (pairs c.C) c.w R →
      ∀ A, c.M.MemberSubset A R →
        (∀ T, Nonempty (RQNodeData (M := c.M) c.w R A T)) →
        ∀ B U, Cond_order_d c.M B U B →
          ∃ (κ P U_t W τ Q_tree Y_tree T₀ : c.M.Domain),
            c.M.IsOrdinal κ ∧ c.M.mem c.w κ ∧
            c.M.CardinalLessOrEqual (pairs c.C) U_t c.w ∧
            c.M.IsPowerSetOf W c.w ∧
            c.M.CardinalLessOrEqual (pairs c.C) W τ ∧
            c.M.mem τ κ ∧
            ∃ (d : RQNodeData (M := c.M) c.w R A κ),
              RQOrbitPoolData (M := c.M) (ω := c.w) (P := P) (U_t := U_t) d ∧
              (∀ x, Fn0_d c.w c.w x →
                (c.M.mem x A ↔ Td_measured_projection_d c.w P Q_tree T₀ U_t x)) ∧
              (∀ x, Fn0_d c.w c.w x →
                (Tp_projection_d (pairs c.C) c.w c.w Q_tree Y_tree T₀ x ↔ c.M.mem x A)) ∧
              ∀ (gc : RQGroundComplement (ZFC.models_zf_l c.C) c.w R A κ P U_t Q_tree Y_tree T₀)
                (H Y F ι₀ ι₁ : c.M.Domain),
                c.M.IsOrdinal H →
                c.M.IsCartesianProduct (pairs c.C) Y c.w H →
                Fseq_space_d (pairs c.C) c.w Y F →
                c.M.IsSetInjectionFromTo (pairs c.C) ι₀ P H →
                c.M.IsSetInjectionFromTo (pairs c.C) ι₁ gc.Λ H →
                  ∃ T₀' T₁',
                    GroundPair (ZFC.models_zf_l c.C) c.w R A H Y F T₀' T₁' ∧
                    QComplements (M := c.M) B U c.w Y F T₀' T₁')
    (tm : TaggedExtensionMeasures.{u}) :
    WFSteel.{u} :=
  wfSteel_of_groundSound_and_taggedMeasures
    (groundSound_of_pool_and_measured_bridge build) tm

end MeasuredLiftChain

section CountableAndFullSteel

/-- Extract the countable-tower reverse inclusion `SteelInclusion` for any
well-founded model directly from `GroundSound` and `TaggedExtensionMeasures`. -/
theorem countable_steel_of_groundSound_and_taggedMeasures
    (sound : GroundSound.{u})
    (tm : TaggedExtensionMeasures.{u})
    (c : Context.{u}) (wf : WellFounded c.M.mem)
    (s : Window c)
    (a : CountablePresentation c.C s.order s.generic)
    (R Γ : c.M.Domain)
    (real : Baire_d (pairs c.C) c.w R)
    (good : TopGamma (M := c.M) c.w R Γ) :
    SteelInclusion c.C s.order s.generic a (w := c.w) R Γ :=
  (wfSteel_of_groundSound_and_taggedMeasures sound tm).1 c wf s a R Γ real good

/-- The full-tower half of `WFSteel` holds unconditionally via `full_reverse_wf`. -/
theorem wfSteel_full_half : WFFullSteel.{u} :=
  full_reverse_wf

/-- Bundled dependency graph witnessing every downstream implication from
`GroundSound`, `GroundTreeBaire`, `MeasuredComplementLift`,
`TaggedExtensionMeasures`, and `CountableTowerTreeSelection` to `WFSteel`. -/
theorem downstream_extRep_dependency_graph :
    (TaggedExtensionMeasures.{u} → ExtensionRepresentation.{u}) ∧
    (GroundSound.{u} → GroundTreeBaire.{u}) ∧
    (GroundSound.{u} → ExtensionRepresentation.{u} → WFSteel.{u}) ∧
    (GroundSound.{u} → TaggedExtensionMeasures.{u} → WFSteel.{u}) ∧
    (GroundTreeBaire.{u} → TaggedExtensionMeasures.{u} → WFSteel.{u}) ∧
    (DownstreamExtRepHypotheses.{u} → WFSteel.{u}) ∧
    (DownstreamMeasuredExtRepHypotheses.{u} → WFSteel.{u}) ∧
    (CountableTowerTreeSelection.{u} → CountableTowerLocalTrees.{u}) ∧
    (CountableTowerLocalTrees.{u} → WFSteel.{u}) ∧
    (CountableTowerTreeSelection.{u} → WFSteel.{u}) ∧
    WFFullSteel.{u} :=
  ⟨extensionRepresentation_of_tagged_measures,
   groundSound_iff_groundTreeBaire.mp,
   steel_of_systems,
   wfSteel_of_groundSound_and_taggedMeasures,
   wfSteel_of_groundTreeBaire_and_tagged_measures,
   DownstreamExtRepHypotheses.toWFSteel,
   DownstreamMeasuredExtRepHypotheses.toWFSteel,
   countable_localTrees_of_selection,
   wfSteel_of_localTrees,
   steel_of_selection,
   full_reverse_wf⟩

end CountableAndFullSteel

end UltimateL.Sealing.Measure
