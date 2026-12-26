import ColumnVpAverageSurj
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.HODSeat.RelativeDegree YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

theorem vp_od_graph_hb {q d a F : M.Domain} (dh : Hb_d q d) (oa : M.IsOrdinal a)
    (ff : M.IsSetFunctionFromTo I F d a) (od : Ob_d q F) : Hb_d q F := by
  apply ha_of_members_l Z (oa_bracket_l.mpr od)
  intro t tf
  obtain ⟨x,xd,y,ya,pair⟩ := (fn0_of_function_l K ff).1 t tf
  exact ha_kpair_l Z (ha_trans_l dh xd) (ha_ordinal_l Z false q (oa.mem ya)) pair

theorem vp_hod_od_theta {S w R x d q p : M.Domain}
    (real : Baire_d I w R) (ad : AD_d I) (dc : Dc_d I w)
    (ord : ∀a,M.mem a S→M.IsOrdinal a) (xr : M.mem x R)
    (deg : RelDegree R S x d) (pair : KPair_d M q S x)
    (cap : ∀y,M.mem y R→(RelLe S y x↔Ob_d q y))
    (so : Ob_d p S) (do' : Ob_d p d) (po : Ob_d q p) :
    ∃v B θ : (hb_model_l Z q).Domain,v.val=w∧B.val=d∧
      Baire_d (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q))) v B∧
      Theta (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q))) B θ∧
      (hb_model_l Z q).IsHartogsNumber (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q))) θ B∧
      (hb_model_l Z q).IsRegularCardinal (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q))) θ∧
      (∃f,M.IsSetFunctionFromTo I f w θ.val∧M.IsSetSurjectiveOnto I f w θ.val)∧
      (∀α,M.mem α θ.val→(∃o,M.mem o α)→∃F,M.IsSetFunctionFromTo I F d α∧M.IsSetSurjectiveOnto I F d α∧Ob_d p F)∧
      ¬∃F,M.IsSetFunctionFromTo I F d θ.val∧M.IsSetSurjectiveOnto I F d θ.val∧Ob_d p F := by
  let H := hb_model_l Z q
  let C := hb_model_zfc_l Z q
  let W := hb_model_zf_l Z q
  let J := kp_pair_l (ZF.modelsKP W)
  let e : FullMap H M := ⟨Subtype.val,fun _ _ h=>Subtype.ext h,
    fun a y=>⟨fun h=>⟨⟨y,ha_trans_l a.property h⟩,h,rfl⟩,fun ⟨b,h,eq⟩=>eq ▸ h⟩⟩
  obtain ⟨v,B,θ,vw,bd,br,th,counted⟩ := vp_hod_countable_hartogs Z real ad dc ord xr deg pair cap
  have Θ := vp_hartogs_real_theta C th
  have reg := vp_hartogs_real_regular C br th
  have θord := (image_ordinal_kp_iff_l e.map e.inj e.full (ZF.modelsKP W) K).mp th.1
  refine ⟨v,B,θ,vw,bd,br,Θ,th,reg,counted,?_,?_⟩
  · intro α aθ ne
    obtain ⟨a,aθ',rfl⟩ := (e.full θ α).mp aθ
    have nea : ∃o,H.mem o a := by
      obtain ⟨o,oa⟩ := ne
      obtain ⟨o',oa',_⟩ := (e.full a o).mp oa
      exact ⟨o',oa'⟩
    have hit : ∃F,H.IsSetFunctionFromTo J F B a∧H.IsSetSurjectiveOnto J F B a :=
      Classical.byContradiction fun h=>Θ.2.2 a aθ' ⟨nea,h⟩
    obtain ⟨F,ff,fo⟩ := hit
    have ffM := image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full ff
    rw [show e.map B=d from bd] at ffM
    have foM : M.IsSetSurjectiveOnto I (e.map F) d (e.map a) := by
      intro y ya
      obtain ⟨y',ya',rfl⟩ := (e.full a y).mp ya
      obtain ⟨r,rB,ry⟩ := fo y' ya'
      exact ⟨r.val,bd ▸ e.mem.mpr rB,(image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1 ..).mp ry⟩
    exact vp_average_surjection Z real ord xr deg (θord.mem aθ) ne so do'
      ⟨q,F.val,pair,ffM,foM,oa_bracket_l.mp (ha_oa_l F.property)⟩
  · rintro ⟨F,ff,fo,Fod⟩
    have hF : Hb_d q F := vp_od_graph_hb Z (bd ▸ B.property) θord ff (ob_trans_l Z po Fod)
    let F' : H.Domain := ⟨F,hF⟩
    have ff' := function_down Z W e (show M.IsSetFunctionFromTo I (e.map F') (e.map B) (e.map θ) from by
      rw [show e.map B=d from bd]; exact ff)
    have fo' : H.IsSetSurjectiveOnto J F' B θ := by
      intro y yt
      obtain ⟨r,rd,ry⟩ := fo y.val (e.mem.mpr yt)
      obtain ⟨r',rB,rfl⟩ := (e.full B r).mp (show M.mem r (e.map B) from by rw [show e.map B=d from bd]; exact rd)
      exact ⟨r',rB,(image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1 ..).mpr ry⟩
    exact Θ.2.1.2 ⟨F',ff',fo'⟩

#print axioms vp_hod_od_theta
end UltimateL.RouteCol

