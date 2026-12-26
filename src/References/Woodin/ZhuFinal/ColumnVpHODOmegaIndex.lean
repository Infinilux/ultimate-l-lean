import ColumnVpBaseSmall
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.HODSeat.RelativeDegree
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
theorem vp_hod_omega_index {q p : M.Domain} {v : (hb_model_l Z q).Domain}
    (omega : (hb_model_l Z q).IsOmega v) :
    ∃Q J : (hb_model_l Z q).Domain,
      (hb_model_l Z q).IsCartesianProduct (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q))) Q v v∧
      (hb_model_l Z q).IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q))) J Q v∧
      Ob_d p Q.val∧Ob_d p J.val := by
  let H := hb_model_l Z q
  let W := hb_model_zf_l Z q
  let Kq := kp_pair_l (ZF.modelsKP W)
  let ee : FullMap H M := ⟨Subtype.val,fun _ _ h=>Subtype.ext h,
    fun a y=>⟨fun h=>⟨⟨y,ha_trans_l a.property h⟩,h,rfl⟩,fun ⟨b,h,eq⟩=>eq ▸ h⟩⟩
  let o := v.val
  have oo : M.IsOrdinal o := (image_ordinal_kp_iff_l ee.map ee.inj ee.full (ZF.modelsKP W) K).mp (omega.isOrdinal (ZF.modelsKP W))
  let N := hb_model_l Z o
  let V := hb_model_zf_l Z o
  let J := kp_pair_l (ZF.modelsKP V)
  let e : FullMap N H := ⟨fun a=>⟨a.val,hb_of_hod_l Z q ((hb_ordinal_parameter_l Z oo).mp a.property)⟩,
    fun a b h=>Subtype.ext (congrArg (fun z : H.Domain=>z.val) h),
    fun a y=>⟨fun h=>⟨⟨y.val,ha_trans_l a.property (show M.mem y.val a.val from h)⟩,h,Subtype.ext rfl⟩,
      fun ⟨z,h,eq⟩=>eq ▸ h⟩⟩
  obtain ⟨w,ww⟩ := ZF.exists_omega V
  have eq : e.map w=v := (omega.eq_l W.1 (image_omega_kp_l e.map e.inj e.full V (ZF.modelsKP W) ww)).symm
  obtainₛ Q,prod := ⟪w × w⟫ using J
  obtain ⟨A,inj⟩ := ZF.countable_product_l J V ww
    (ZF.exists_inclusionInjection V J (fun _ h=>h)) (ZF.exists_inclusionInjection V J (fun _ h=>h)) prod
  have od (a : N.Domain) : Ob_d p (e.map a).val :=
    ob_of_od_l Z p ((ob_ordinal_parameter_l Z oo).mp (oa_bracket_l.mp (ha_oa_l a.property)))
  exact ⟨e.map Q,e.map A,eq ▸ image_product_l e.map e.inj e.full prod,
    eq ▸ image_injection_l e.map e.inj e.full inj,od Q,od A⟩
#print axioms vp_hod_omega_index
end UltimateL.RouteCol
