import UltimateL_WoodinGHLarsonFibreGeneric
import UltimateL_WoodinGHLarsonSmallCollapse

/-! Native collapse generics over arbitrary full ZFC submodels. This
applies in particular when the ground here is the bare name extension
HOD[p][x], not necessarily the relative HOD of a parameter pair. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive
open UltimateL.Sealing
variable {M N : Structure.{0}} (Z : M.Models ZF) (C : N.Models ZFC)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "W" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP W)

theorem gh_woodin_full_collapse_generic (e : FullMap N M) {w R : M.Domain} (k : N.Domain)
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (count : M.CardinalLessOrEqual J (e.map k) w) :
    ∃ (v D O : N.Domain) (G : M.Domain), N.IsOmega v ∧ Fseq_space_d I v k D ∧
      Cond_order_d N D O D ∧ (∀ a b, Entry_d N a b O ↔ N.mem a D ∧ N.mem b D ∧ N.MemberSubset b a) ∧
      M.MemberSubset G (e.map D) ∧ Generic_d N D O D (fun a => M.mem (e.map a) G) := by
  obtain ⟨v,vw⟩ := ZF.exists_omega W
  have eq : e.map v = w := (image_omega_kp_l e.map e.inj e.full W K vw).eq_l Z.1 real.1
  obtain ⟨D,O,space,order,read⟩ := fseq_collapse_order_l W vw k
  have space' := image_fseq_l W Z e.map e.inj e.full vw (image_omega_kp_l e.map e.inj e.full W K vw) space
  have countD : M.CardinalLessOrEqual J (e.map D) w := by
    have ww := ZF.exists_inclusionInjection Z J (show M.MemberSubset w w from fun _ h => h)
    apply ZF.fseq_bound_l J Z real.1 ⟨ZF.omega_cardinal_l J Z real.1,ww⟩
    · exact count
    · simpa only [eq] using space'
  obtain ⟨Pow,pow⟩ := ZF.exists_powerSet W D
  obtain ⟨α,_,oα,ff,fo⟩ := ZFC.ordinal_enum_l C I Pow
  obtain ⟨h,hi,_⟩ := ZF.exists_rightInverseInjection_of_surjection_from_ordinal W I oα ff fo
  obtain ⟨a,empty,av⟩ := vw.1.1
  have af : Fn0_d a k a := ⟨fun x hx => (empty x hx).elim,fun i ii => (empty i ii).elim,
    fun i ii => (empty i ii).elim⟩
  have ab := (space a).mpr ⟨a,av,fn0_function_l (ZF.modelsKP W) af⟩
  have az : a ≠ D := fun eq => KP.mem_irrefl_d (ZF.modelsKP W) D (eq ▸ ab)
  obtain ⟨G,_,gb,hg⟩ := gh_larson_fibre_generic_of_countable_poset Z W e
    (by rw [eq]; exact real) ad (by rw [eq]; exact dc) order pow oα ⟨h,hi⟩
    (by rw [eq]; exact countD) ab az
  exact ⟨v,D,O,G,vw,space,order,read,gb,hg⟩

#print axioms gh_woodin_full_collapse_generic
end UltimateL.Intro.RankMarker
