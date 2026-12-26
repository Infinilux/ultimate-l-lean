import ColumnLCFDGoodProgramSelector
import ColumnVpStrategyCapture
import ColumnLCFDGXActualData
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
open YesMetaZFC.Model.Forcing.Internal
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- The extra fixed data for the one LCFD 5.15 reflection history
really belongs to HOD and is OD from its original parameter. No
choice of a representative of the relative degree enters this data. -/
theorem local_selector_deck_metadata {S w R x d q p:M.Domain}
    (real:Baire_d I w R) (xr:M.mem x R) (deg:RelDegree R S x d)
    (po:Ob_d q p) (so:Ob_d p S) (do':Ob_d p d)
    {v B T D0:(hb_model_l Z q).Domain}
    (dd:B.val=d)
    (br:Baire_d (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q))) v B)
    (space:Fseq_space_d (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q))) v v T)
    (to':Ob_d p T.val) (dO:Ob_d p D0.val):
    ∃Top Qf Jf ext D:(hb_model_l Z q).Domain,
      VpTopDegree S d Top.val∧Ob_d p Top.val∧(hb_model_l Z q).MemberSubset Top B∧
      (∃y,(hb_model_l Z q).mem y Top)∧
      (hb_model_l Z q).IsCartesianProduct (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q))) Qf T T∧
      (hb_model_l Z q).IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q))) Jf Qf v∧
      Ob_d p Qf.val∧Ob_d p Jf.val∧LCSelectorMeta (M:=hb_model_l Z q) ext Top T Qf Jf∧
      KPair_d (hb_model_l Z q) D D0 ext∧Ob_d p D.val:=by
  let N:=hb_model_l Z q
  let W:=hb_model_zf_l Z q
  let C:=hb_model_zfc_l Z q
  let J:=kp_pair_l (ZF.modelsKP W)
  let e:FullMap N M:=⟨Subtype.val,fun _ _ h=>Subtype.ext h,
    fun a y=>⟨fun h=>⟨⟨y,ha_trans_l a.property h⟩,h,rfl⟩,fun ⟨b,h,eq⟩=>eq ▸ h⟩⟩
  have dh:Hb_d q d:=dd ▸ B.property
  obtain ⟨Top,top,topO,xtop,sub⟩:=vp_hod_top_degree Z real xr deg dh po so do'
  obtain ⟨Qf,Jf,qp,ji,qo,jo⟩:=vp_hod_pair_index (p:=p) Z br.1 space
  obtain ⟨ext,md⟩:=selector_meta_exists C Top T Qf Jf
  obtain ⟨D,pad⟩:=J.total D0 ext
  obtain ⟨v0,u0,ep,vp,up⟩:=md
  have uo:=ob_pair_l Z p qo jo (image_kpair_l e.map e.full up)
  have vo:=ob_pair_l Z p to' uo (image_kpair_l e.map e.full vp)
  have eo:=ob_pair_l Z p topO vo (image_kpair_l e.map e.full ep)
  refine ⟨Top,Qf,Jf,ext,D,top,topO,?_,?_,qp,ji,qo,jo,⟨v0,u0,ep,vp,up⟩,pad,
    ob_pair_l Z p dO eo (image_kpair_l e.map e.full pad)⟩
  · intro y yt
    exact e.mem.mp (show M.mem y.val B.val from dd.symm ▸ sub y.val (e.mem.mpr yt))
  · obtain ⟨y,yt,_⟩:=(e.full Top x).mp xtop
    exact ⟨y,yt⟩

#print axioms local_selector_deck_metadata
end UltimateL.RouteCol.LCFD
