import ColumnLCFDStrongCompareSets
import ColumnLCFDActualStrongSource
import ColumnLCFDGXFour
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 2500000

/-- All three disjoint comparison cases are canonical OD sets of the
same reflected-stage history and the same two real/ordinal parameters. -/
theorem local_strong_compare_od {S w R x d q p:M.Domain}
    (real:Baire_d I w R) (ord:∀a,M.mem a S→M.IsOrdinal a)
    (xr:M.mem x R) (deg:RelDegree R S x d) (pair:KPair_d M q S x)
    (so:Ob_d p S) (do':Ob_d p d)
    {D H len Clock fc g:(hb_model_l Z q).Domain}
    (od:∀i:Fin 6,Ob_d p ([D,H,len,Clock,fc,g].get i).val):
    ∃Above Below Equal:(hb_model_l Z q).Domain,
      LCAboveSet (hb_model_zfc_l Z q) D H len Clock fc g Above∧
      LCBelowSet (hb_model_zfc_l Z q) D H len Clock fc g Below∧
      LCEqualSet (hb_model_zfc_l Z q) D H len Clock fc g Equal∧
      Ob_d p Above.val∧Ob_d p Below.val∧Ob_d p Equal.val := by
  let L:=hb_model_l Z q
  let W:=hb_model_zf_l Z q
  let C:=hb_model_zfc_l Z q
  obtain ⟨A,ar⟩:=above_set_exists C D H len Clock fc g
  obtain ⟨B,br⟩:=below_set_exists C D H len Clock fc g
  obtain ⟨E,er⟩:=equal_set_exists C D H len Clock fc g
  let env:Env L 6:=⟨fun i=>[D,H,len,Clock,fc,g].get i,fun _=>D⟩
  refine ⟨A,B,E,ar,br,er,?_,?_,?_⟩
  · let ψ:UnarySchema 6:=⟨closedₛ lcAboveSet_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) .newest⟩
    apply vp_hod_unique_od Z real ord xr deg pair so do' ψ env od A
    intro U
    have rd:ψ.denote env U↔LCAboveSet C D H len Clock fc g U:=by
      simp only [ψ,schema_eval,lcAboveSet_sat_l C];rfl
    exact rd.trans ⟨fun h=>W.1.eq_of_same_members _ _ fun i=>(h i).trans (ar i).symm,fun e=>e.symm ▸ ar⟩
  · let ψ:UnarySchema 6:=⟨closedₛ lcBelowSet_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) .newest⟩
    apply vp_hod_unique_od Z real ord xr deg pair so do' ψ env od B
    intro U
    have rd:ψ.denote env U↔LCBelowSet C D H len Clock fc g U:=by
      simp only [ψ,schema_eval,lcBelowSet_sat_l C];rfl
    exact rd.trans ⟨fun h=>W.1.eq_of_same_members _ _ fun i=>(h i).trans (br i).symm,fun e=>e.symm ▸ br⟩
  · let ψ:UnarySchema 6:=⟨closedₛ lcEqualSet_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) .newest⟩
    apply vp_hod_unique_od Z real ord xr deg pair so do' ψ env od E
    intro U
    have rd:ψ.denote env U↔LCEqualSet C D H len Clock fc g U:=by
      simp only [ψ,schema_eval,lcEqualSet_sat_l C];rfl
    exact rd.trans ⟨fun h=>W.1.eq_of_same_members _ _ fun i=>(h i).trans (er i).symm,fun e=>e.symm ▸ er⟩

#print axioms local_strong_compare_od
end UltimateL.RouteCol.LCFD
