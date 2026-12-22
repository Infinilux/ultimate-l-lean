import UltimateL_SteelCriterion
import UltimateL_SteelRQAdapter
import UltimateL_TreeComplement

/-!
# GroundSound reduced to forcing-complementing trees

The universal-Baire side of GroundSound is already characterized by
TreeBaire in `UltimateL_TreeComplement`.  This file records the exact
reduction for the measure representation used by the Steel development.
It does not assume or postulate the missing representation-to-tree step.
-/

namespace UltimateL.Sealing.Measure

open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open UltimateL.Intro

universe u
variable {M : Structure.{u}}

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

variable {w R : M.Domain}

/-- Exact form of the remaining GroundSound obligation: every sufficiently
complete measure representation must yield a complementing-tree witness
for every forcing. -/
theorem sound_iff_treeBaire (real : Baire_d I w R) :
    Sound (M := M) w R ↔
      forall A, M.MemberSubset A R ->
        (forall T, Represents (M := M) w R A T) ->
          UltimateL.Sealing.TreeBaire Z w R A := by
  constructor
  · intro hs A sub hrep
    exact (UltimateL.Sealing.theorem32_exact (M := M) CM real sub).mp
      (hs A sub hrep)
  · intro ht A sub hrep
    exact (UltimateL.Sealing.theorem32_exact (M := M) CM real sub).mpr
      (ht A sub hrep)

/-- The forward construction needed by GroundSound can be supplied as a
separate lemma.  This wrapper contains no extra axiom: it only applies the
already formalized Theorem 3.2 equivalence. -/
theorem sound_of_treeBaire (real : Baire_d I w R)
    (h : forall A, M.MemberSubset A R ->
      (forall T, Represents (M := M) w R A T) ->
        UltimateL.Sealing.TreeBaire Z w R A) :
    Sound (M := M) w R := by
  intro A sub hrep
  exact (UltimateL.Sealing.theorem32_exact (M := M) CM real sub).mpr
    (h A sub hrep)


/-- GroundSound with its topological conclusion replaced by the equivalent
forcing-complementing-tree criterion. -/
def GroundTreeBaire : Prop :=
  forall (c : Context.{u}), WellFounded c.M.mem -> forall R,
    Baire_d (pairs c.C) c.w R ->
      forall A, c.M.MemberSubset A R ->
        (forall T, Represents (M := c.M) c.w R A T) ->
          UltimateL.Sealing.TreeBaire (ZFC.models_zf_l c.C) c.w R A

/-- The global GroundSound problem is exactly the representation-to-tree
problem.  This equivalence is unconditional; the hard direction is not
hidden in an axiom or an additional hypothesis. -/
theorem groundSound_iff_groundTreeBaire :
    GroundSound.{u} ↔ GroundTreeBaire.{u} := by
  constructor
  · intro hs c wf R real A sub hrep
    exact (sound_iff_treeBaire (M := c.M) c.C real).mp
      (hs c wf R real) A sub hrep
  · intro ht c wf R real
    exact sound_of_treeBaire (M := c.M) c.C real
      (ht c wf R real)

end UltimateL.Sealing.Measure
