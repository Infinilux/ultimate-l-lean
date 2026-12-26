import YesMetaZFC.Model.Forcing.Ground.SmallMeasureRows
import YesMetaZFC.Model.Forcing.Proper.Hereditary.Cardinal
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.MeasureNormalization

/-! Preserve the literal measurable comparison budget needed by the
matched symmetric-collapse construction after actual small forcing. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal LargeCardinal

universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

theorem gh_steel_fresh_measurable {P U z b w μ m : M.Domain}
    (O : Cond_order_d M P U z)
    {G} (gen : Generic_d M P U z G) (gb : G b)
    (j : M.Domain → (extension_l M Z P U z G).Domain)
    (ji : Function.Injective j)
    (jf : ∀ a y, (extension_l M Z P U z G).mem y (j a) ↔ ∃ x, M.mem x a ∧ j x = y)
    (jc : ∀ a t, Check_d M b a t → Qval_d M P U z G t (j a))
    (hw : M.IsOmega w) (meas : Measurable_d I m)
    (μm : M.mem μ m) (sz : M.CardinalLessOrEqual I P μ) :
    Measurable_d (kp_pair_l (ZF.modelsKP (preserves_zf_l O Z gen))) (j m) := by
  let ZE := preserves_zf_l O Z gen
  obtain ⟨nm,ultra,nonprincipal,complete,normal⟩ := measurable_normal_l I (ZFC.models_zfdc_l C) meas
  obtain ⟨w',_,hw',wm,_,_,_⟩ := meas.2
  have wm' : M.mem w m := (hw'.eq_l Z.1 hw) ▸ wm
  obtain ⟨f,fs⟩ := sz
  obtain ⟨D,newM,_,_⟩ := sm_measure_l C O gen gb ji jf jc μm fs meas.1.1
    (⟨ultra,nonprincipal,complete,normal⟩ : Nm_measure_d m nm)
  have card := small_cardinal_l O C gen hw wm' μm ⟨f,fs⟩ gb j ji jf jc meas.1
  exact ⟨card,j w,D,image_omega_kp_l j ji jf Z (ZF.modelsKP ZE) hw,
    (image_member_l j ji jf).mpr wm',newM.ultra,newM.nonprincipal,newM.complete⟩

#print axioms gh_steel_fresh_measurable
end UltimateL.Intro.RankMarker
