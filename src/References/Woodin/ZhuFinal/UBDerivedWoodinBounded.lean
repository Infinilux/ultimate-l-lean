import UBDerivedBoundedDescent
import UBScaleSmallShell
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol
variable {M E : Structure.{0}} (Z : M.Models ZF) (ZE : E.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "KE" => ZF.modelsKP ZE
local_alias "I" => kp_pair_l KE
set_option maxHeartbeats 2000000

include Z ZE in
/-- Every set of final HOD below a genuine Woodin cardinal which is
countable in the original AD universe is an original ground object.
This does not use regularity of the supremum of the Woodin cardinals
(which is typically singular in the final HOD). -/
theorem vp_hod_woodin_rank_descent (e : FullMap M E) {w R κ : M.Domain} {O : E.Domain}
    (real : Baire_d J w R) (real' : Baire_d I (e.map w) (e.map R))
    (small : M.CardinalLessOrEqual J κ w)
    {δ V x : (hb_model_l ZE O).Domain}
    (eq : δ.val=e.map κ)
    (woodin : Woodin_d (kp_pair_l (ZF.modelsKP (hb_model_zf_l ZE O))) δ)
    (rank : V_d (kp_pair_l (ZF.modelsKP (hb_model_zf_l ZE O))) δ V)
    (xV : (hb_model_l ZE O).mem x V) :
    ∃ y,e.map y=x.val := by
  let N := hb_model_l ZE O
  let W := hb_model_zf_l ZE O
  let JN := kp_pair_l (ZF.modelsKP W)
  let j : FullMap N E := ⟨Subtype.val,fun _ _ eq=>Subtype.ext eq,
    fun a y=>⟨fun h=>⟨⟨y,ha_trans_l a.property h⟩,h,rfl⟩,fun ⟨b,h,eq⟩=>eq ▸ h⟩⟩
  obtain ⟨v,V₀,hv,vδ,reg,strong,_,_⟩ := woodin
  have her := ZFC.inaccessible_hereditary_l JN (hb_model_zfc_l ZE O) hv vδ reg strong rank
  obtain ⟨T,μ,tc,μδ,ft,fi⟩ := (her x).mp xV
  have tr := image_transitive_l j.map j.full tc.1
  have xt := j.mem.mpr tc.2.1
  obtain ⟨μ₀,μκ,μeq⟩ := (e.full κ μ.val).mp (eq ▸ μδ)
  obtain ⟨f,ff⟩ := small
  have kOrd : M.IsOrdinal κ := (KP.kp_ord_image_l K KE e.map e.inj e.full).mpr
    (eq ▸ (KP.kp_ord_image_l (ZF.modelsKP W) KE j.map j.inj j.full).mp reg.isCardinal.1)
  obtain ⟨g,gi⟩ := ZF.exists_inclusionInjection Z J (kOrd.transitive μ₀ μκ)
  have count := ZF.exists_compositionInjection Z J gi ff
  have inject := image_injection_l j.map j.inj j.full
    (hEM:=W.1) (hPM:=KP.exists_pair (ZF.modelsKP W)) (hEN:=ZE.1) (hPN:=KP.exists_pair KE) fi
  exact vp_bounded_carrier_descent Z ZE e real real' count tr xt
    ⟨j.map ft,show E.IsSetInjectionFromTo I (j.map ft) T.val (e.map μ₀) from μeq.symm ▸ inject⟩

#print axioms vp_hod_woodin_rank_descent
end UltimateL.HODSeat.RelativeDegree.Vopenka
