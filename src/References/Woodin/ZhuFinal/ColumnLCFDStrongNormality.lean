import ColumnLCFDClaimCSource
import ColumnLCFDStrongStepOne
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

/-- Strong normality of the one actual stopped run, before formation
    of its extender. No generic measure or normalization axiom is used. -/
theorem actual_strong_normality {R x p':M.Domain}
    (real:Baire_d I w R) (ord:∀a,M.mem a S→M.IsOrdinal a)
    (xr:M.mem x R) (deg:RelDegree R S x d) (pair:KPair_d M q S x)
    (so:Ob_d p' S) (do':Ob_d p' d) (old:Ob_d p' p) (po:Ob_d q p')
    (good:Good 3 S w d T0 p') (space:Fseq_space_d I w w T0)
    {c g Lrg:(hb_model_l Z q).Domain}
    (ct:(hb_model_l Z q).mem c src.θ) (ck:(hb_model_l Z q).mem src.T.κ c)
    (gf:(hb_model_l Z q).IsSetFunctionFromTo I0 g src.T.κ src.T.κ)
    (go:Ob_d p' g.val)
    (orig:StrongStageLarge Z src c Lrg)
    (bound:∀i,(hb_model_l Z q).mem i Lrg→∀s:StampedStage C src.T.Q src.θ src.B src.T.P src.T.F src.T.H src.T.len src.T.κ i,
      ∃v,Rd_entry_d s.a v g∧(hb_model_l Z q).mem v s.c):
    ∃α f Equal:(hb_model_l Z q).Domain,∃pC:M.Domain,
      (hb_model_l Z q).mem α c∧(hb_model_l Z q).mem f src.B∧LCProxyCodeRank C src.D c f α∧
      LCEqualSet C src.D src.T.H src.T.len src.Clock f g Equal∧StrongStageLarge Z src c Equal∧
      KPair_d M pC p' f.val∧Good 1 S w d T0 pC:=by
  have existsRank:∃α f Equal:(hb_model_l Z q).Domain,(hb_model_l Z q).mem f src.B∧
      LCProxyCodeRank C src.D c f α∧LCEqualSet C src.D src.T.H src.T.len src.Clock f g Equal∧StrongStageLarge Z src c Equal:=by
    apply Classical.byContradiction
    intro no
    have bad:StrongNoEqual Z src c g:=fun i f E fr rank eq lg=>no ⟨i,f,E,fr,rank,eq,lg⟩
    obtain ⟨step⟩:=actual_strong_step_one Z src real ord xr deg pair so do' old po good space ct gf go orig bound bad
    obtain ⟨α,fc,E,pC,ac,fr,rank,eq,le,pc,gc⟩:=local_claimC_finish Z src real ord xr deg pair step.SOD step.dOD step.old
      step.good space ct ck gf step.gOD step.tagReal step.tagOD step.topRank step.large step.less step.cover
    exact no ⟨α,fc,E,fr,rank,eq,le⟩
  obtain ⟨α,f,E,fr,rf,eq,le⟩:=existsRank
  have ac:=lc_proxy_rank_lt C rf
  have good2:Good 2 S w d T0 p':=fun h=>good (vp_ambient_failure_monotone Z 2 S w d T0 p' h)
  obtain ⟨fc,Sel,pC,fcr,sc,sf,rank,pc,gc⟩:=strong_source_good_rank Z src real ord xr deg pair so do' old ct ac 1 good2
  have prev:Ob_d pC p':=(ordered_pair_ob Z pc).1
  have fcO:Ob_d pC fc.val:=(ordered_pair_ob Z pc).2
  obtain ⟨A,B,E',V0,V1,V2,ar,br,eq',ap,bp,ep,ad,bd,ed⟩:=
    strong_source_compare_det Z src real ord xr deg pair (ob_trans_l Z prev so) (ob_trans_l Z prev do')
      (ob_trans_l Z prev old) gc space ct fcO (ob_trans_l Z prev go)
  obtain ⟨B',lb,read⟩:=strong_source_equal_large Z src ct fr fcr rf rank
  have hZF:(hb_model_l Z q).Models ZF:=W
  have hKP:=ZF.modelsKP hZF
  obtainₛ EC,ecr:=⟪i∈src.T.len | i∉E'⟫
  rcases gx_determined_large C (z:=src.z) (o:=src.o) (fun i ie=>((eq' i).mp ie).1) ecr ep ed with yes|bad
  · exact ⟨α,fc,E',pC,ac,fcr,rank,eq',yes,pc,gc⟩
  · obtain ⟨i,ii,ib,ie,ic⟩:=source_claim_three Z src ct B' E EC lb le bad
    obtain ⟨s⟩:=src.T.stage i ii
    obtain ⟨β,rb,rb'⟩:=read i ib s
    obtain ⟨β',val,rb'',gv,eqv⟩:=(equal_set_stage_read C src.T src.clockInj src.clockSpec ii s eq).mp ie
    have meq:=strong_source_rank_unique Z src s.cθ rb rb''
    have eqβ:=meq.trans eqv
    exact (((ecr i).mp ic).2 ((equal_set_stage_read C src.T src.clockInj src.clockSpec ii s eq').mpr ⟨β,val,rb',gv,eqβ⟩)).elim
end
#print axioms actual_strong_normality
end UltimateL.RouteCol.LCFD
