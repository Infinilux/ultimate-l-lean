import ColumnVpHODODGame
import UltimateL_WoodinGHProgramGraph
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker UltimateL.HODSeat.RelativeDegree
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
theorem vp_hod_arithmetic_basis {q p : M.Domain}
    {v B : (hb_model_l Z q).Domain}
    (real : Baire_d (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q))) v B) :
    ∃b : Basis (hb_model_l Z q),b.Valid (hb_model_zf_l Z q) B ∧
      Ob_d p b.w.val∧Ob_d p b.T.val∧Ob_d p b.U.val∧Ob_d p b.V.val∧Ob_d p b.E.val∧Ob_d p b.d.val := by
  let H := hb_model_l Z q
  let W := hb_model_zf_l Z q
  let J := kp_pair_l (ZF.modelsKP W)
  let ee : FullMap H M := ⟨Subtype.val,fun _ _ h=>Subtype.ext h,
    fun a y=>⟨fun h=>⟨⟨y,ha_trans_l a.property h⟩,h,rfl⟩,fun ⟨b,h,eq⟩=>eq ▸ h⟩⟩
  let o := v.val
  have oo : M.IsOrdinal o := (image_ordinal_kp_iff_l ee.map ee.inj ee.full (ZF.modelsKP W) K).mp (real.1.isOrdinal (ZF.modelsKP W))
  let N := hb_model_l Z o
  let V := hb_model_zf_l Z o
  let J₀ := kp_pair_l (ZF.modelsKP V)
  let e : FullMap N H := ⟨fun a=>⟨a.val,hb_of_hod_l Z q ((hb_ordinal_parameter_l Z oo).mp a.property)⟩,
    fun a b h=>Subtype.ext (congrArg (fun z : H.Domain=>z.val) h),
    fun a y=>⟨fun h=>⟨⟨y.val,ha_trans_l a.property (show M.mem y.val a.val from h)⟩,h,Subtype.ext rfl⟩,
      fun ⟨z,h,eq⟩=>eq ▸ h⟩⟩
  obtain ⟨v₀,vω⟩ := ZF.exists_omega V
  obtain ⟨R₀,r₀⟩ := baire_exists_l J₀ V vω
  obtain ⟨b,bv⟩ := basis_exists V r₀
  have eq : e.map b.w=v := (real.1.eq_l W.1 (image_omega_kp_l e.map e.inj e.full V (ZF.modelsKP W) bv.reals.1)).symm
  have valid : (b.map e.map).Valid W B := by
    refine ⟨(show Baire_d J (e.map b.w) B from eq.symm ▸ real),finite_natural_space_image W V e bv.reals.1 bv.finite,
      image_product_l e.map e.inj e.full bv.two,image_product_l e.map e.inj e.full bv.three,
      image_injection_l e.map e.inj e.full bv.index,e.mem.mpr bv.digit⟩
  have od (a : N.Domain) : Ob_d p (e.map a).val :=
    ob_of_od_l Z p ((ob_ordinal_parameter_l Z oo).mp (oa_bracket_l.mp (ha_oa_l a.property)))
  exact ⟨b.map e.map,valid,od b.w,od b.T,od b.U,od b.V,od b.E,od b.d⟩


include Z in
theorem vp_hod_tags_od {q p : M.Domain}
    {v B : (hb_model_l Z q).Domain}
    (real : Baire_d (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q))) v B) :
    ∃a b t u : (hb_model_l Z q).Domain,GhTags (M:=hb_model_l Z q) B a b t u∧
      Ob_d p a.val∧Ob_d p b.val∧Ob_d p t.val∧Ob_d p u.val := by
  let H := hb_model_l Z q
  let W := hb_model_zf_l Z q
  let J := kp_pair_l (ZF.modelsKP W)
  let ee : FullMap H M := ⟨Subtype.val,fun _ _ h=>Subtype.ext h,
    fun a y=>⟨fun h=>⟨⟨y,ha_trans_l a.property h⟩,h,rfl⟩,fun ⟨b,h,eq⟩=>eq ▸ h⟩⟩
  let o := v.val
  have oo : M.IsOrdinal o := (image_ordinal_kp_iff_l ee.map ee.inj ee.full (ZF.modelsKP W) K).mp (real.1.isOrdinal (ZF.modelsKP W))
  let N := hb_model_l Z o
  let V := hb_model_zf_l Z o
  let J₀ := kp_pair_l (ZF.modelsKP V)
  let e : FullMap N H := ⟨fun a=>⟨a.val,hb_of_hod_l Z q ((hb_ordinal_parameter_l Z oo).mp a.property)⟩,
    fun a b h=>Subtype.ext (congrArg (fun z : H.Domain=>z.val) h),
    fun a y=>⟨fun h=>⟨⟨y.val,ha_trans_l a.property (show M.mem y.val a.val from h)⟩,h,Subtype.ext rfl⟩,
      fun ⟨z,h,eq⟩=>eq ▸ h⟩⟩
  obtain ⟨v₀,vω⟩ := ZF.exists_omega V
  obtain ⟨R₀,r₀⟩ := baire_exists_l J₀ V vω
  have eq : e.map v₀=v := (real.1.eq_l W.1 (image_omega_kp_l e.map e.inj e.full V (ZF.modelsKP W) vω)).symm
  have read (x : N.Domain) (xr : N.mem x R₀) : H.mem (e.map x) B :=
    (real.2 _).mpr (eq ▸ image_function_l (hEN:=W.1) (hPN:=KP.exists_pair (ZF.modelsKP W)) e.map e.inj e.full ((r₀.2 x).mp xr))
  obtain ⟨a,b,t,u,tags⟩ := gh_tags V r₀
  have od (x : N.Domain) : Ob_d p (e.map x).val :=
    ob_of_od_l Z p ((ob_ordinal_parameter_l Z oo).mp (oa_bracket_l.mp (ha_oa_l x.property)))
  refine ⟨e.map a,e.map b,e.map t,e.map u,
    ⟨read a tags.ar,read b tags.br,read t tags.tr,read u tags.ur,
      fun h=>tags.ab (e.inj h),fun h=>tags.at' (e.inj h),fun h=>tags.au (e.inj h),
      fun h=>tags.bt (e.inj h),fun h=>tags.bu (e.inj h),fun h=>tags.tu (e.inj h)⟩,od a,od b,od t,od u⟩

#print axioms vp_hod_tags_od
#print axioms vp_hod_arithmetic_basis
end UltimateL.RouteCol

