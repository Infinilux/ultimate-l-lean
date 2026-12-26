import ColumnLCFDStrongMinCoverage
import ColumnLCFDEtaTag
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 2500000

section
variable {q p S w d T0:M.Domain}
local notation "L" => hb_model_l Z q
local notation "W" => hb_model_zf_l Z q
local notation "C" => hb_model_zfc_l Z q
local notation "I0" => kp_pair_l (ZF.modelsKP W)
variable (src:LocalStrongSource Z q p S w d T0)

structure StrongStepOneData (c g:(hb_model_l Z q).Domain) (p':M.Domain) where
  eta : (hb_model_l Z q).Domain
  eη : (hb_model_l Z q).Domain
  stages : (hb_model_l Z q).Domain
  par : M.Domain
  etaOrd : (hb_model_l Z q).IsOrdinal eta
  etaBound : eta=c∨(hb_model_l Z q).mem eta c
  tagReal : (hb_model_l Z q).mem eη src.B
  topRank : LCProxyEtaRank C src.D c eη eta
  old : Ob_d par p
  previous : Ob_d par p'
  localPar : Ob_d q par
  SOD : Ob_d par S
  dOD : Ob_d par d
  gOD : Ob_d par g.val
  tagOD : Ob_d par eη.val
  good : Good 2 S w d T0 par
  large : StrongStageLarge Z src c stages
  less : ∀i,(hb_model_l Z q).mem i stages→
    ∀s:StampedStage C src.T.Q src.θ src.B src.T.P src.T.F src.T.H src.T.len src.T.κ i,
    ∃v η,Rd_entry_d s.a v g∧LCProxyEtaRank C src.D s.c eη η∧(hb_model_l Z q).mem v η
  cover : StrongAboveCoverage Z src c g eta

/-- Complete genuine first drop of LCFD 5.32: actual least eta,
one true retained two-good position and tagged ordinal representative,
large comparison with the local eta, and a rank-wise Above source in
that same position. -/
theorem actual_strong_step_one {R x p':M.Domain}
    (real:Baire_d I w R) (ord:∀a,M.mem a S→M.IsOrdinal a)
    (xr:M.mem x R) (deg:RelDegree R S x d) (pair:KPair_d M q S x)
    (so:Ob_d p' S) (do':Ob_d p' d) (old:Ob_d p' p) (po:Ob_d q p')
    (good:Good 3 S w d T0 p') (space:Fseq_space_d I w w T0)
    {c g Lrg:(hb_model_l Z q).Domain}
    (ct:(hb_model_l Z q).mem c src.θ)
    (gf:(hb_model_l Z q).IsSetFunctionFromTo I0 g src.T.κ src.T.κ)
    (go:Ob_d p' g.val)
    (orig:StrongStageLarge Z src c Lrg)
    (bound:∀i,(hb_model_l Z q).mem i Lrg→
      ∀s:StampedStage C src.T.Q src.θ src.B src.T.P src.T.F src.T.H src.T.len src.T.κ i,
      ∃v,Rd_entry_d s.a v g∧(hb_model_l Z q).mem v s.c)
    (no:StrongNoEqual Z src c g):
    Nonempty (StrongStepOneData Z src c g p') := by
  have oc:=src.hart.1.mem ct
  obtain ⟨η,oη,_ηbound,min,last⟩:=least_below_candidate C (D:=src.D) (w:=src.v) (R:=src.B)
    (Ar:=src.Ar) (J:=src.J) (Q:=src.T.Q) (H:=src.T.H) (len:=src.T.len)
    (T:=src.Tfin) (z:=src.z) (o:=src.o) (Clock:=src.Clock) (g:=g) oc
  rcases last with eq|candidate
  · subst η
    have good2:Good 2 S w d T0 p':=fun h=>good (vp_ambient_failure_monotone Z 2 S w d T0 p' h)
    have liftOD {a:M.Domain} (h:Ob_d p a):Ob_d p' a:=ob_trans_l Z old h
    obtain ⟨eη,tag,tagOD⟩:=local_eta_tag_od Z real ord xr deg pair so do' src.real src.zw src.tags.ar
      (liftOD src.vo) (liftOD src.bo) (liftOD src.zo) (liftOD src.aO)
    obtain ⟨er,k,kr,kc,sp⟩:=tag
    have rank := (proxy_eta_full_read C src.real src.pad src.packet src.arith ct er kr src.tags.ar sp
      (kc src.z src.zw) src.ne (i:=c)).mpr rfl
    have less : ∀i,(hb_model_l Z q).mem i Lrg→
      ∀s:StampedStage C src.T.Q src.θ src.B src.T.P src.T.F src.T.H src.T.len src.T.κ i,
        ∃v η,Rd_entry_d s.a v g∧LCProxyEtaRank C src.D s.c eη η∧(hb_model_l Z q).mem v η := by
      intro i il s
      obtain ⟨v,gv,vc⟩:=bound i il s
      exact ⟨v,s.c,gv,(proxy_eta_full_read C src.real src.pad src.packet src.arith s.cθ er kr src.tags.ar sp
        (kc src.z src.zw) src.ne).mpr rfl,vc⟩
    have cover:=strong_source_min_coverage Z src real ord xr deg pair so do' old good2 space ct gf go min no
    exact ⟨⟨c,eη,Lrg,p',oc,.inl rfl,er,rank,old,ob_parameter_l Z p',po,so,do',go,tagOD,good2,orig,less,cover⟩⟩
  · obtain ⟨f,fr,B,rank,br,lb⟩:=candidate
    have ηc:=lc_proxy_rank_lt C rank
    obtain ⟨fη,Sel,pη,fηr,_,_,rη,pp,good2⟩:=strong_source_good_rank Z src
      real ord xr deg pair so do' old ct ηc 2 good
    obtain ⟨prev,fηo⟩:=ordered_pair_ob Z pp
    have newold:=ob_trans_l Z prev old
    have nso:=ob_trans_l Z prev so
    have ndo:=ob_trans_l Z prev do'
    have ngo:=ob_trans_l Z prev go
    have newpo:Ob_d q pη:=ob_pair_l Z q po (oa_bracket_l.mp (ha_oa_l fη.property)) pp
    have one:Good 1 S w d T0 pη:=fun h=>good2 (vp_ambient_failure_monotone Z 1 S w d T0 pη h)
    obtain ⟨_A',B',_E',_A0,B0,_E0,_ar',br',_er',_ap,bp,_ep,_ad,bd,_ed⟩:=
      strong_source_compare_det Z src real ord xr deg pair nso ndo newold one space ct fηo ngo
    have lb':StrongStageLarge Z src c B':=
      strong_source_below_transfer Z src ct fr fηr rank rη br br' lb bp bd
    have liftOD {a:M.Domain} (h:Ob_d p a):Ob_d pη a:=ob_trans_l Z newold h
    obtain ⟨eη,tag,tagOD⟩:=local_eta_tag_od Z real ord xr deg pair nso ndo src.real src.ow fηr
      (liftOD src.vo) (liftOD src.bo) (liftOD src.oo) fηo
    obtain ⟨er,k,kr,kc,sp⟩:=tag
    have rank' := (proxy_eta_proper_read C src.real src.pad src.packet src.arith ct er kr fηr sp
      (kc src.z src.zw) src.ne (i:=η)).mpr rη
    have less : ∀i,(hb_model_l Z q).mem i B'→
      ∀s:StampedStage C src.T.Q src.θ src.B src.T.P src.T.F src.T.H src.T.len src.T.κ i,
        ∃v η,Rd_entry_d s.a v g∧LCProxyEtaRank C src.D s.c eη η∧(hb_model_l Z q).mem v η := by
      intro i il s
      have jj:=lb'.1 i il
      obtain ⟨β,v,rb,gv,lt⟩:=(below_set_stage_read C src.T src.clockInj src.clockSpec jj s br').mp il
      exact ⟨v,β,gv,(proxy_eta_proper_read C src.real src.pad src.packet src.arith s.cθ er kr fηr sp
        (kc src.z src.zw) src.ne).mpr rb,lt⟩
    have cover:=strong_source_min_coverage Z src real ord xr deg pair nso ndo newold good2 space ct gf ngo min no
    exact ⟨⟨η,eη,B',pη,oη,.inr ηc,er,rank',newold,prev,newpo,nso,ndo,ngo,tagOD,good2,lb',less,cover⟩⟩

end
#print axioms actual_strong_step_one
end UltimateL.RouteCol.LCFD
