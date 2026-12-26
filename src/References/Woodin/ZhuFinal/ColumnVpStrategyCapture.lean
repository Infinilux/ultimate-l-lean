import ColumnVpStrategyFull
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.HODSeat.RelativeDegree
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- The arithmetic product of finite histories and its countable
numbering can both be chosen in actual parameter-free HOD. -/
theorem vp_hod_pair_index {q p : M.Domain}
    {v T : (hb_model_l Z q).Domain}
    (omega : (hb_model_l Z q).IsOmega v)
    (space : Fseq_space_d (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q))) v v T) :
    ∃Q J : (hb_model_l Z q).Domain,
      (hb_model_l Z q).IsCartesianProduct (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q))) Q T T∧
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
  obtain ⟨T',tt⟩ := ZF.fseq_space_exists_l J V ww w
  have teq : e.map T'=T := W.1.eq_of_same_members _ _ fun a=>
    ((finite_natural_space_image W V e ww tt a).trans (eq.symm ▸ space a).symm)
  obtain ⟨E,num⟩ := gs_number_exists_l J V ww tt
  obtainₛ Q,prod := ⟪T' × T'⟫ using J
  obtain ⟨A,inj⟩ := ZF.countable_product_l J V ww ⟨E,num.function⟩ ⟨E,num.function⟩ prod
  have od (a : N.Domain) : Ob_d p (e.map a).val :=
    ob_of_od_l Z p ((ob_ordinal_parameter_l Z oo).mp (oa_bracket_l.mp (ha_oa_l a.property)))
  exact ⟨e.map Q,e.map A,teq ▸ image_product_l e.map e.inj e.full prod,
    eq ▸ image_injection_l e.map e.inj e.full inj,od Q,od A⟩

theorem vp_hod_local_prestrategy_rud_capture {S w R x d q : M.Domain}
    (real : Baire_d I w R) (ord : ∀a,M.mem a S→M.IsOrdinal a)
    (xr : M.mem x R) (deg : RelDegree R S x d) (pair : KPair_d M q S x)
    {v B T Q J : (hb_model_l Z q).Domain}
    (vw : v.val=w) (dd : B.val=d)
    (br : Baire_d (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q))) v B)
    (space : Fseq_space_d (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q))) v v T)
    (prod : (hb_model_l Z q).IsCartesianProduct (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q))) Q T T)
    (inj : (hb_model_l Z q).IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q))) J Q v)
    {F C U : M.Domain} (local' : RelLe S F d)
    (cont : VpStrategicPrestrategy Z w d T.val F)
    (closed' : Rd_closed_d C) (trans : M.TransitiveSet C)
    (uc : M.mem U C) (ut : M.TransitiveSet U)
    (wu : M.mem w U) (ru : M.mem d U) (tu : M.mem T.val U)
    (qu : M.mem Q.val U) (ju : M.mem J.val U) : M.mem F C := by
  let H := hb_model_l Z q
  let W := hb_model_zf_l Z q
  let e : FullMap H M := ⟨Subtype.val,fun _ _ h=>Subtype.ext h,
    fun a y=>⟨fun h=>⟨⟨y,ha_trans_l a.property h⟩,h,rfl⟩,fun ⟨b,h,eq⟩=>eq ▸ h⟩⟩
  obtain ⟨L,seed⟩ := seed_exists Z S x
  obtain ⟨V,factor⟩ := seed_exists Z S d
  have same := relative_degree_factor Z real xr seed deg factor
  have fu := (same F).mpr ((rel_le_seed Z factor).mp local')
  let F₀ : H.Domain := ⟨F,relative_factor_all_hb Z real.1 ord (fn0_of_function_l K ((real.2 x).mp xr)) seed pair F fu⟩
  have cnt : VpStrategicPrestrategy Z (e.map v) (e.map B) (e.map T) (e.map F₀) := by
    change VpStrategicPrestrategy Z v.val B.val T.val F
    rw [vw,dd]
    exact cont
  exact vp_prestrategy_full_rud_capture Z W e br space prod inj cnt closed' trans uc ut (show M.mem v.val U from vw.symm ▸ wu) (show M.mem B.val U from dd.symm ▸ ru) tu qu ju

#print axioms vp_hod_pair_index
#print axioms vp_hod_local_prestrategy_rud_capture
end UltimateL.RouteCol

