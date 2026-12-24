import UltimateL_WoodinGHFixedHfMove
import UltimateL_WoodinGHOrdinalUnionBase

/-!
DC suffices for regularity of the Hartogs ordinal of ω. No choice in
the object model is used beyond the countable union lemma.
-/
namespace UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive Pmax LargeCardinal Stationary
open UltimateL.Sealing UltimateL.Sealing.Levy
open UltimateL.Intro.RankMarker

open UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Measure FilterZF
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "P₀" => ZF.models_kpi_l Z

variable {w R κ A S U Y α X B D F V i T C E q x b : M.Domain}

theorem gh_hf_omega_one_regular (hw : M.IsOmega w) (dc : Dc_d J w)
    (hart : M.IsHartogsNumber J κ w) : M.IsRegularCardinal J κ := by
  have lim := co_hartogs_omega_limit_l K hw hart
  refine ⟨hart.isCardinal Z J,lim.hasCofinalOrdinalSequence_self Z J,?_⟩
  rintro g ⟨f,cf⟩
  rcases KP.ordinal_trichotomy_l K hart.1 cf.2.1.1.1.1 with e | kg | gk
  · exact .inl e
  · exact .inr kg
  have fn := cf.isSetFunctionFromTo
  obtain ⟨X,ran,un⟩ := cf.2.2.1.2.2
  apply False.elim
  apply hart.not_cardinalLessOrEqual K
  apply gh_dc_countable_indexed_union Z hw dc ((hart.2 g (hart.1.mem gk)).mp gk) fn.1
  · intro i S _ ins
    have sk := fn.output_mem_of_pairMember ins
    exact (hart.2 S (hart.1.mem sk)).mp sk
  intro x
  rw [un]
  constructor
  · rintro ⟨v,vx,xv⟩
    obtain ⟨i,iv⟩ := (ran v).mp vx
    exact ⟨i,v,fn.input_mem_of_pairMember iv,iv,xv⟩
  rintro ⟨i,S,_,ins,xs⟩
  exact ⟨S,(ran S).mpr ⟨i,ins⟩,xs⟩

#print axioms gh_hf_omega_one_regular
end UltimateL.Intro.WeakCollapse.OrdinaryMeasures
