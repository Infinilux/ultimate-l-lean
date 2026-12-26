import ColumnVpGroundHartogs
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.HODSeat.RelativeDegree YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

theorem vp_hod_degree_chart {S w R x d p : M.Domain}
    (real : Baire_d I w R) (ord : ∀a,M.mem a S→M.IsOrdinal a) (xr : M.mem x R)
    (deg : RelDegree R S x d) (pair : KPair_d M p S x)
    (cap : ∀y,M.mem y R→(RelLe S y x↔Ob_d p y)) :
    ∃v B : (hb_model_l Z p).Domain,v.val=w∧B.val=d∧
      Baire_d (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z p))) v B := by
  let H := hb_model_l Z p
  let W := hb_model_zf_l Z p
  let J := kp_pair_l (ZF.modelsKP W)
  let e : FullMap H M := ⟨Subtype.val,fun _ _ h=>Subtype.ext h,
    fun a y=>⟨fun h=>⟨⟨y,ha_trans_l a.property h⟩,h,rfl⟩,fun ⟨b,h,eq⟩=>eq ▸ h⟩⟩
  obtain ⟨v,vw⟩ := ZF.exists_omega W
  have eq : e.map v=w := (real.1.eq_l Z.1 (image_omega_kp_l e.map e.inj e.full W K vw)).symm
  obtain ⟨B,br⟩ := baire_exists_l J W vw
  obtain ⟨U,seed⟩ := seed_exists Z S x
  have hb := relative_factor_all_hb Z real.1 ord (fn0_of_function_l K ((real.2 x).mp xr)) seed pair
  have same : B.val=d := Z.1.eq_of_same_members _ _ fun y=>by
    constructor
    · intro yB
      obtain ⟨y',yr,rfl⟩ := (e.full B y).mp yB
      have yf := image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full ((br.2 y').mp yr)
      rw [eq] at yf
      have yR := (real.2 y'.val).mpr yf
      exact (deg _).mpr ⟨yR,(cap _ yR).mpr (oa_bracket_l.mp (ha_oa_l y'.property))⟩
    · intro yd
      obtain ⟨yr,le⟩ := (deg y).mp yd
      let y' : H.Domain := ⟨y,hb y ((rel_le_seed Z seed).mp le)⟩
      have yf : M.IsSetFunctionFromTo I (e.map y') (e.map v) (e.map v) := by
        rw [eq]; exact (real.2 y).mp yr
      exact e.mem.mpr ((br.2 y').mpr (function_down Z W e yf))
  exact ⟨v,B,eq,same,br⟩

theorem vp_hod_countable_hartogs {S w R x d p : M.Domain}
    (real : Baire_d I w R) (ad : AD_d I) (dc : Dc_d I w) (ord : ∀a,M.mem a S→M.IsOrdinal a) (xr : M.mem x R)
    (deg : RelDegree R S x d) (pair : KPair_d M p S x)
    (cap : ∀y,M.mem y R→(RelLe S y x↔Ob_d p y)) :
    ∃v B θ : (hb_model_l Z p).Domain,v.val=w∧B.val=d∧
      Baire_d (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z p))) v B∧
      (hb_model_l Z p).IsHartogsNumber (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z p))) θ B∧
      ∃f,M.IsSetFunctionFromTo I f w θ.val∧M.IsSetSurjectiveOnto I f w θ.val := by
  let H := hb_model_l Z p
  let C := hb_model_zfc_l Z p
  let e : FullMap H M := ⟨Subtype.val,fun _ _ h=>Subtype.ext h,
    fun a y=>⟨fun h=>⟨⟨y,ha_trans_l a.property h⟩,h,rfl⟩,fun ⟨b,h,eq⟩=>eq ▸ h⟩⟩
  obtain ⟨v,B,vw,bd,br⟩ := vp_hod_degree_chart Z real ord xr deg pair cap
  obtain ⟨θ,th,f,ff,fo⟩ := vp_ground_hartogs_countable Z C e real ad dc br
  exact ⟨v,B,θ,vw,bd,br,th,f,ff,fo⟩

#print axioms vp_hod_degree_chart
#print axioms vp_hod_countable_hartogs
end UltimateL.RouteCol

