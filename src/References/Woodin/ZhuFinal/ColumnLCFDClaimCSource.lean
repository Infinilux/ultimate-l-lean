import ColumnLCFDClaimAB
import ColumnLCFDStrongCompareDet
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 8000000
section
variable {q p S w d T0:M.Domain}
local notation "L" => hb_model_l Z q
local notation "W" => hb_model_zf_l Z q
local notation "C" => hb_model_zfc_l Z q
local notation "I0" => kp_pair_l (ZF.modelsKP W)
variable (src:LocalStrongSource Z q p S w d T0)

/-- Actual end of 5.32 after Step 1. The final rank code is chosen
    in the still-two-good position, independently of the tail code. -/
theorem local_claimC_finish {R x pη:M.Domain}
    (real:Baire_d I w R) (ord:∀a,M.mem a S→M.IsOrdinal a)
    (xr:M.mem x R) (deg:RelDegree R S x d) (pair:KPair_d M q S x)
    (so:Ob_d pη S) (do':Ob_d pη d) (old:Ob_d pη p)
    (good:Good 2 S w d T0 pη) (space:Fseq_space_d I w w T0)
    {c h eta eη Y:(hb_model_l Z q).Domain}
    (ct:(hb_model_l Z q).mem c src.θ) (ck:(hb_model_l Z q).mem src.T.κ c)
    (hf:(hb_model_l Z q).IsSetFunctionFromTo I0 h src.T.κ src.T.κ)
    (ho:Ob_d pη h.val) (er:(hb_model_l Z q).mem eη src.B) (eO:Ob_d pη eη.val)
    (etaRank:LCProxyEtaRank C src.D c eη eta)
    (lessLarge:LCGXLarge C src.v src.B src.Ar src.J src.T.Q src.T.H c src.T.len src.Tfin src.z src.o Y)
    (less:∀i,(hb_model_l Z q).mem i Y→∀s:StampedStage C src.T.Q src.θ src.B src.T.P src.T.F src.T.H src.T.len src.T.κ i,
      ∃v eta',Rd_entry_d s.a v h∧LCProxyEtaRank C src.D s.c eη eta'∧(hb_model_l Z q).mem v eta')
    (source:∀i,(hb_model_l Z q).mem i c→(hb_model_l Z q).mem i eta→
      ∃fc Sel E0,(hb_model_l Z q).mem fc src.B∧LCSelectorCode W src.v src.B src.Tfin src.Qf src.Jf fc Sel∧
      (hb_model_l Z q).IsSetFunctionFromTo I0 Sel src.B src.B∧
      LCProxyCodeRank C src.D c fc i∧LCAboveSet C src.D src.T.H src.T.len src.Clock fc h E0∧
      LCGXLarge C src.v src.B src.Ar src.J src.T.Q src.T.H c src.T.len src.Tfin src.z src.o E0):
    ∃α fc Equal:(hb_model_l Z q).Domain,∃pC:M.Domain,
      (hb_model_l Z q).mem α c∧(hb_model_l Z q).mem fc src.B∧LCProxyCodeRank C src.D c fc α∧
      LCEqualSet C src.D src.T.H src.T.len src.Clock fc h Equal∧
      LCGXLarge C src.v src.B src.Ar src.J src.T.Q src.T.H c src.T.len src.Tfin src.z src.o Equal∧
      KPair_d M pC pη fc.val∧Good 1 S w d T0 pC:=by
  obtain ⟨e,e1,Good2,S2,p1,eR,e1R,pp,good1,sub,gO,sO,large,clock,loc,miss,rd⟩:=
    local_claimAB Z src real ord xr deg pair so do' old good space ct ck hf ho er eO etaRank lessLarge less source
  obtain ⟨α,last⟩:=gx_claimC_top_last C src.T src.real src.pad src.packet sub er eR e1R
    (source_claim_three Z src ct) large (fun i ii s is=>(clock i ii s).mpr is) loc miss
  have unique c' (ct':(hb_model_l Z q).mem c' src.θ) η η' (l:LCProxyEtaRank C src.D c' eη η) (r:LCProxyEtaRank C src.D c' eη η'):η=η':=
    proxy_eta_unique_native C src.real src.finite src.af src.rows src.pad src.packet src.arith src.md
      src.topSub src.topNonempty src.ne ct' l r
  obtain ⟨Past,past,_⟩:=proxy_past_set_exists C (H:=src.T.H) (h:=h) (Good:=Good2) (eη:=eη) (e:=e) src.pad src.packet
  obtain ⟨Q,fib,_⟩:=proxy_fibre_set_exists C (c:=c) (e:=e) (α:=α) src.pad src.packet
  have aeta:=((tail_last_exact C src.pad src.packet etaRank (fun η r=>unique c ct η eta r etaRank) past fib).mp last).1
  have ac:(hb_model_l Z q).mem α c:=(proxy_eta_bound C etaRank).elim (fun eq=>eq ▸ aeta)
    (fun et=>(src.hart.1.mem ct).transitive eta et α aeta)
  obtain ⟨fc,Sel,pC,fr,sc,sf,rank,pc,gc⟩:=strong_source_good_rank Z src real ord xr deg pair so do' old ct ac 1 good
  have oldη:Ob_d pC pη:=(ordered_pair_ob Z pc).1
  have oldC:Ob_d pC p:=ob_trans_l Z oldη old
  have fo:Ob_d pC fc.val:=(ordered_pair_ob Z pc).2
  have ho':Ob_d pC h.val:=ob_trans_l Z oldη ho
  obtain ⟨A,B,E,V0,V1,V2,ar,br,eq,ap,bp,ep,ad,bd,ed⟩:=
    strong_source_compare_det Z src real ord xr deg pair (ob_trans_l Z oldη so) (ob_trans_l Z oldη do') oldC gc space ct fo ho'
  have le:=gx_claimC_rank_large C src.T src.real src.pad src.packet sub src.clockInj src.clockSpec unique er eR e1R fr
    (source_claim_three Z src ct) large (fun i ii s is=>(clock i ii s).mpr is) loc last rank rd eq ep ed
  exact ⟨α,fc,E,pC,ac,fr,rank,eq,le,pc,gc⟩
end
#print axioms local_claimC_finish
end UltimateL.RouteCol.LCFD
