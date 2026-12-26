import UltimateL_TdMeasuredRepresentation
import UltimateL_SteelRecodedComplement

/-!
# Ground soundness from the internal Steel system

The forcing poset determines the completeness index. For this index we
use the given representation, construct the measured tree and its RQ
complement, and put the two trees on a common ordinal alphabet.
-/

namespace UltimateL.Sealing.Measure

open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open UltimateL.Sealing UltimateL.Intro

universe u
variable {M : Structure.{u}}

/-- From the original representation hypothesis in an externally countable
ZFC model, produce complementary trees for every forcing. -/
theorem sound_of_countable_base_hit (C : M.Models ZFC)
    (count : ∃ enum : Nat → M.Domain, Function.Surjective enum)
    {w R : M.Domain} (real : Baire_d (pairs C) w R) :
    Sound (M := M) w R := by
  apply sound_of_treeBaire C real
  intro A _ repr
  apply treeBaire_of_measured_presentations C count real
  intro κ ok wk
  let d := (repr κ).toRQNodeData
  obtain ⟨Q,S,D,U,pair,words,tree,small,pool,_,measured,proj⟩ :=
    d.measured_tree C real.1 real ok wk
  exact ⟨U,Q,S,D,d,small,pool,pair,words,tree,measured,proj⟩

/-- Ground soundness for the original countable tower criterion. -/
theorem groundSound : GroundSound.{u} :=
  fun c _ _ real => sound_of_countable_base_hit c.C c.count real

end UltimateL.Sealing.Measure
