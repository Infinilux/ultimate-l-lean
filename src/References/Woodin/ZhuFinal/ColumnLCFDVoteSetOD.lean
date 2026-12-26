import ColumnLCFDVote
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 1200000

theorem local_vote_set_od {S w R x d q p:M.Domain}
    (real:Baire_d I w R) (ord:∀a,M.mem a S→M.IsOrdinal a)
    (xr:M.mem x R) (deg:RelDegree R S x d) (pair:KPair_d M q S x)
    (so:Ob_d p S) (do':Ob_d p d)
    {D H len n κ f Y:(hb_model_l Z q).Domain}
    (od:∀i:Fin 7,Ob_d p ([D,H,len,n,κ,f,Y].get i).val):
    ∃V,LCVoteSet (hb_model_zfc_l Z q) D H len n κ f Y V∧Ob_d p V.val:=by
  let L:=hb_model_l Z q
  let W:=hb_model_zf_l Z q
  let C:=hb_model_zfc_l Z q
  obtain ⟨V,vr⟩:=vote_set_exists C D H len n κ f Y
  let ψ:UnarySchema 7:=⟨closedₛ lcVoteSet_m (.bound 1) (.bound 2) (.bound 3) (.bound 4)
    (.bound 5) (.bound 6) (.bound 7) .newest⟩
  let η:Env L 7:=⟨fun i=>[D,H,len,n,κ,f,Y].get i,fun _=>D⟩
  refine ⟨V,vr,?_⟩
  apply vp_hod_unique_od Z real ord xr deg pair so do' ψ η od V
  intro V'
  have sat:ψ.denote η V'↔LCVoteSet C D H len n κ f Y V':=by
    simp only [ψ,η,schema_eval,lcVoteSet_sat_l C];rfl
  exact sat.trans ⟨fun h=>W.1.eq_of_same_members V' V (fun i=>(h i).trans (vr i).symm),
    fun eq=>eq.symm ▸ vr⟩

#print axioms local_vote_set_od
end UltimateL.RouteCol.LCFD
