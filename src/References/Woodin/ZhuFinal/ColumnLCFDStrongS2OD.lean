import ColumnLCFDStrongS2
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- Semantic S2 is OD under the SAME one-good parameter; no OD of
a particular reflected query/program code is needed. -/
theorem local_strong_s2_od {S w R x d q p:M.Domain}
    (real:Baire_d I w R) (ord:∀a,M.mem a S→M.IsOrdinal a)
    (xr:M.mem x R) (deg:RelDegree R S x d) (pair:KPair_d M q S x)
    (so:Ob_d p S) (do':Ob_d p d)
    {D H κ h Good eη e Gstage:(hb_model_l Z q).Domain}
    (od:∀i:Fin 8,Ob_d p ([D,H,κ,h,Good,eη,e,Gstage].get i).val):
    ∃S2:(hb_model_l Z q).Domain,LCStrongS2Set (hb_model_zfc_l Z q) D H κ h Good eη e Gstage S2∧Ob_d p S2.val:=by
  let L:=hb_model_l Z q
  let W:=hb_model_zf_l Z q
  let C:=hb_model_zfc_l Z q
  obtain ⟨S2,sr⟩:=strong_s2_exists C D H κ h Good eη e Gstage
  let ψ:UnarySchema 8:=⟨closedₛ lcStrongS2Set_m (.bound 1) (.bound 2) (.bound 3) (.bound 4)
    (.bound 5) (.bound 6) (.bound 7) (.bound 8) .newest⟩
  let env:Env L 8:=⟨fun i=>[D,H,κ,h,Good,eη,e,Gstage].get i,fun _=>D⟩
  refine ⟨S2,sr,?_⟩
  apply vp_hod_unique_od Z real ord xr deg pair so do' ψ env od S2
  intro S2'
  have sat:ψ.denote env S2'↔LCStrongS2Set C D H κ h Good eη e Gstage S2':=by
    simp only [ψ,schema_eval,lcStrongS2Set_sat_l C];rfl
  exact sat.trans ⟨fun h=>W.1.eq_of_same_members _ _ fun i=>(h i).trans (sr i).symm,fun eq=>eq.symm ▸ sr⟩

theorem local_clock_subset_od {S w R x d q p:M.Domain}
    (real:Baire_d I w R) (ord:∀a,M.mem a S→M.IsOrdinal a)
    (xr:M.mem x R) (deg:RelDegree R S x d) (pair:KPair_d M q S x)
    (so:Ob_d p S) (do':Ob_d p d)
    {κ Clock Gstage Good:(hb_model_l Z q).Domain}
    (ko:Ob_d p κ.val) (co:Ob_d p Clock.val) (go:Ob_d p Gstage.val)
    (read:LCClockSubset (L:=hb_model_l Z q) κ Clock Gstage Good):Ob_d p Good.val:=by
  let L:=hb_model_l Z q
  let W:=hb_model_zf_l Z q
  let ψ:UnarySchema 3:=⟨closedₛ lcClockSubset_m (.bound 1) (.bound 2) (.bound 3) .newest⟩
  let env:Env L 3:=⟨fun i=>[κ,Clock,Gstage].get i,fun _=>κ⟩
  apply vp_hod_unique_od Z real ord xr deg pair so do' ψ env
    (Fin.cases ko (Fin.cases co (Fin.cases go (fun i=>i.elim0)))) Good
  intro E
  have sat:ψ.denote env E↔LCClockSubset (L:=L) κ Clock Gstage E:=by
    simp only [ψ,schema_eval,lcClockSubset_sat_l W.1];rfl
  exact sat.trans ⟨fun h=>W.1.eq_of_same_members _ _ fun i=>(h i).trans (read i).symm,fun eq=>eq.symm ▸ read⟩

#print axioms local_strong_s2_od
#print axioms local_clock_subset_od
end UltimateL.RouteCol.LCFD
