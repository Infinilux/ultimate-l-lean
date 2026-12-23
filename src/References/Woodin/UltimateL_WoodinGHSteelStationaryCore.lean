import UltimateL_SteelTransport
import UltimateL_TdRejectionSupport
import YesMetaZFC.SetTheory.Stationary.CountableStageCollapse

/-! Steel DMT Lemma 4.5(1) on the actual countable stationary tower.
A δ-index-complete measure has a ground core inside every set of its
generic image measure. The required completeness on each stationary
condition is obtained from the true Woodin-rank size bound, not supplied
as a separate storage or approximation hypothesis. -/
namespace UltimateL.Sealing.Measure
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open UltimateL.Sealing UltimateL.Intro
variable {M : Structure.{0}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {w δ V P U : M.Domain} {G : M.Domain → Prop}
  (order : ∀ a b, Entry_d M a b U ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M:=M) a b)
  (gen : Generic_d M P U P G)
  (hw : M.IsOmega w) (woodin : Woodin_d I δ) (rank : V_d I δ V)
  (carrier : Ct_carrier_d I w V P) (pres : CountablePresentation C order gen)
local_alias "N" => ft_structure_l Z order gen
local_alias "ZN" => ZFC.models_zf_l (ft_models_zfc_l C hw rank (Ct_carrier_d.refines_l I carrier) order gen)

include woodin hw rank carrier in
private theorem steel_ct_condition_size {p : M.Domain} (pP : M.mem p P) :
    M.CardinalLessOrEqual I p δ := by
  obtain ⟨w',_,hw',w'δ,reg,strong,_,_⟩ := woodin
  have wδ := (hw'.eq_l Z.1 hw) ▸ w'δ
  obtain ⟨e,eb⟩ := ZFC.inaccessible_enumeration_l I C hw wδ reg strong rank
  obtainₛ v,inv := ⟪invₛ(e)⟫ via eb
  have pv : M.MemberSubset p V := (v_transitive_l I rank).memberSubset (((carrier p).mp pP).1.1)
  obtain ⟨f,inj⟩ := ZF.exists_inclusionInjection Z I pv
  exact ZF.exists_compositionInjection Z I inj inv.1

include hw woodin rank carrier in
theorem steel_ct_high_complete_image_core {X μ : M.Domain}
    (ultra : FilterZF.Maximal_d (ℳ:=M) X μ) (complete : CompleteOn (M:=M) δ μ)
    {Y : N.Domain} (small : N.MemberSubset Y (pres.j X)) :
    N.mem Y (pres.j μ) ↔ ∃ B, M.mem B μ ∧ N.MemberSubset (pres.j B) Y := by
  have good p (pg : G p) : CompleteOn (M:=M) p μ := by
    obtain ⟨f,inj⟩ := steel_ct_condition_size C hw woodin rank carrier (gen.proper p pg).1
    exact CompleteOn.of_index_injection Z ultra.1.2.1 complete inj
  have element : Elementary pres.j := countable_elementary C order gen hw rank carrier pres
  have imageUltra := (push_good Z ZN pres.j element ultra complete).1
  have pts p (pg : G p) : ∃ x, M.mem x p := by
    obtain ⟨_,_,_,_,stat⟩ := ((carrier p).mp (gen.proper p pg).1).1
    exact stat.2.2.1
  have memImage (a b : M.Domain) : N.mem (pres.j a) (pres.j b) ↔ M.mem a b :=
    ft_image_member_l Z order gen pts (pres.image a) (pres.image b)
  exact ⟨ground_core C order gen pres good,
    fun ⟨B,bμ,sub⟩ => imageUltra.1.2.2.1 (pres.j B) Y ((memImage B μ).mpr bμ) sub small⟩

#print axioms steel_ct_high_complete_image_core
end UltimateL.Sealing.Measure
