import ColumnLCFDCoordAnchorLarge
import ColumnLCFDScalarBridge

namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF LargeCardinal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree

variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 6000000
section
variable {q p S w d T0:M.Domain}
local notation "L" => hb_model_l Z q
local notation "W" => hb_model_zf_l Z q
local notation "C" => hb_model_zfc_l Z q
local notation "I0" => kp_pair_l (ZF.modelsKP W)
variable (E:LocalStrongSourceExt Z q p S w d T0 lcfd_extender_tests)

theorem coord_anchor_od {R x p':M.Domain}
    (real:Baire_d I w R) (ord:∀a,M.mem a S→M.IsOrdinal a)
    (xr:M.mem x R) (deg:RelDegree R S x d) (pair:KPair_d M q S x)
    (so:Ob_d p' S) (do':Ob_d p' d) (old:Ob_d p' p)
    {f a i:(hb_model_l Z q).Domain} (io:(hb_model_l Z q).IsOrdinal i) (fo:Ob_d p' f.val) (ao:Ob_d p' a.val):
    ∃B,LCCoordAnchor C E.base.D E.base.T.H E.base.T.len f a i B∧Ob_d p' B.val:=by
  obtain ⟨B,br⟩:=coord_anchor_exists C E.base.D E.base.T.H E.base.T.len f a i
  have lift {v:M.Domain} (h:Ob_d p v):Ob_d p' v:=ob_trans_l Z old h
  have iO:=strong_source_ordinal_od Z (q:=q) (p':=p') io
  let ψ:UnarySchema 6:=⟨closedₛ lcCoordAnchor_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) .newest⟩
  let ρ:Env L 6:=⟨fun k=>[E.base.D,E.base.T.H,E.base.T.len,f,a,i].get k,fun _=>E.base.D⟩
  refine ⟨B,br,?_⟩
  have od6:∀k:Fin 6,Ob_d p' ([E.base.D,E.base.T.H,E.base.T.len,f,a,i].get k).val:=by
    intro k
    have cases:k=0∨k=1∨k=2∨k=3∨k=4∨k=5:=by omega
    rcases cases with h|h|h|h|h|h <;> subst k
    · exact lift E.base.dO
    · exact lift E.base.ho
    · exact lift E.base.lenO
    · exact fo
    · exact ao
    · exact iO
  apply vp_hod_unique_od Z real ord xr deg pair so do' ψ ρ od6 B
  intro B'
  have sat:ψ.denote ρ B'↔LCCoordAnchor C E.base.D E.base.T.H E.base.T.len f a i B':=by
    simp only [ψ,schema_eval,lcCoordAnchor_sat_l C];rfl
  exact sat.trans ⟨fun h=>W.1.eq_of_same_members _ _ fun j=>(h j).trans (br j).symm,fun eq=>eq.symm ▸ br⟩
end
#print axioms coord_anchor_od
end UltimateL.RouteCol.LCFD
