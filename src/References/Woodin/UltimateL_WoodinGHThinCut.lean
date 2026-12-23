import UltimateL_WoodinGHThinMap
import UltimateL_WoodinGHUnpresentedTests

/-! The rank cut contains exactly the HOD reals. HC elementarity
therefore survives passage from HOD to this cut. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax
local_alias "H" => hod_model_l Z
local_alias "W" => ZFC.models_zf_l (hod_zfc Z)
local_alias "I" => kp_pair_l (ZF.modelsKP W)

variable (d : RankCut W) (k : (d.model W).Models ZFC)
local_alias "C" => d.model W
local_alias "D" => ZFC.models_zf_l k
variable {w r : C.Domain} {R : M.Domain}

noncomputable def ghThinCutMap : FullMap C M :=
  (⟨Subtype.val,fun _ _ h => Subtype.ext h,
    rank_inclusion (v_transitive_l _ d.rank) d.ne⟩ : FullMap C H).composed (ghHodIncl Z)

theorem gh_thin_cut (real : Baire_d (pairs k) w r)
    (upper : Baire_d J w.val.val R) (ad : AD_d J) (dc : Dc_d J w.val.val) :
    GhThinMap (ghThinCutMap Z d) w := by
  let inc : FullMap C H := ⟨Subtype.val,fun _ _ h => Subtype.ext h,
    rank_inclusion (v_transitive_l _ d.rank) d.ne⟩
  have low := cut_baire_up W d D real
  exact gh_thin_compose D W inc (ghHodIncl Z)
    (gh_thin_same_reals D W inc real low (ZFC.dc_l (pairs k) k real.1))
    (gh_thin_hod Z low.1 upper ad dc)

#print axioms gh_thin_cut
end UltimateL.Intro.RankMarker
