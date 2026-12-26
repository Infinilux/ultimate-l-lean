import ColumnLCFDProxyCodingOD
import ColumnLCFDStrongRangeTransfer
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

theorem local_strong_target_od {S w R x d q p:M.Domain}
    (real:Baire_d I w R) (ord:∀a,M.mem a S→M.IsOrdinal a)
    (xr:M.mem x R) (deg:RelDegree R S x d) (pair:KPair_d M q S x)
    (so:Ob_d p S) (do':Ob_d p d)
    {D D0 ext v B θ A P a b t u extra Ar J idx z o Top T Qf Jf N G U
      Q H len Clock c g eta:(hb_model_l Z q).Domain}
    (af:(hb_model_l Z q).IsSetFunction (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q))) A)
    (pad:KPair_d (hb_model_l Z q) D D0 ext)
    (pkt:LCProgramPacket (M:=hb_model_l Z q) D0 v B θ A P a b t u extra)
    (arith:LCGXArithmetic (M:=hb_model_l Z q) extra Ar J idx z o)
    (md:LCSelectorMeta (M:=hb_model_l Z q) ext Top T Qf Jf)
    (ct:(hb_model_l Z q).mem c θ)
    (pc:LCProxyCoding (hb_model_zfc_l Z q) v B A c P a b t u N G U)
    (od:∀i:Fin 8,Ob_d p ([D,Q,H,len,Clock,c,g,eta].get i).val):
    ∃E:(hb_model_l Z q).Domain,LCStrongTarget (hb_model_zfc_l Z q) D Q H len Clock c g eta E∧Ob_d p E.val:=by
  let L:=hb_model_l Z q
  let W:=hb_model_zf_l Z q
  let C:=hb_model_zfc_l Z q
  obtain ⟨E,et⟩:=strong_target_exists C af pad pkt arith md ct pc
  let ψ:UnarySchema 8:=⟨closedₛ lcStrongTarget_m (.bound 1) (.bound 2) (.bound 3) (.bound 4)
    (.bound 5) (.bound 6) (.bound 7) (.bound 8) .newest⟩
  let env:Env L 8:=⟨fun i=>[D,Q,H,len,Clock,c,g,eta].get i,fun _=>v⟩
  refine ⟨E,et,?_⟩
  apply vp_hod_unique_od Z real ord xr deg pair so do' ψ env od E
  intro E'
  have sat:ψ.denote env E'↔LCStrongTarget C D Q H len Clock c g eta E':=by
    simp only [ψ,schema_eval,lcStrongTarget_sat_l C];rfl
  exact sat.trans ⟨fun h=>W.1.eq_of_same_members _ _ fun r=>(h r).trans (et r).symm,fun eq=>eq.symm ▸ et⟩

#print axioms local_strong_target_od
end UltimateL.RouteCol.LCFD
