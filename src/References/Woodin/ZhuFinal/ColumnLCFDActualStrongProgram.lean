import ColumnLCFDStrongTargetOD
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_option maxHeartbeats 8000000

/-- The whole actual second drop of 5.32. The initial cover
program is obtained using the old two-good position. A single
strategic move then gives a real code that is one-good and whose
Top-filtered rows are safe and hit every actual proxy fibre. -/
theorem local_actual_strong_program {S w R x d q p T0:M.Domain}
    (real:Baire_d I w R) (ord:∀a,M.mem a S→M.IsOrdinal a)
    (xr:M.mem x R) (deg:RelDegree R S x d) (pair:KPair_d M q S x)
    (so:Ob_d p S) (do':Ob_d p d)
    (good:Good 2 S w d T0 p) (space:Fseq_space_d I w w T0)
    {D D0 ext v B θ A P a b t u extra Ar J idx z o Top T Qf Jf N G U
      Q H len Clock c g eta:(hb_model_l Z q).Domain}
    (vw:v.val=w) (dd:B.val=d) (tt:T.val=T0)
    (br:Baire_d (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q))) v B)
    (finite:Fseq_space_d (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q))) v v T)
    (number:Gs_number_d (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q))) v T idx)
    (ze:∀b,¬(hb_model_l Z q).mem b z) (zw:(hb_model_l Z q).mem z v) (ow:(hb_model_l Z q).mem o v)
    (prod:(hb_model_l Z q).IsCartesianProduct (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q))) Qf T T)
    (inj:(hb_model_l Z q).IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q))) Jf Qf v)
    (top:VpTopDegree S d Top.val)
    (bs:(hb_model_l Z q).MemberSubset Top B) (bn:∃y,(hb_model_l Z q).mem y Top)
    (af:(hb_model_l Z q).IsSetFunction (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q))) A)
    (pad:KPair_d (hb_model_l Z q) D D0 ext)
    (pkt:LCProgramPacket (M:=hb_model_l Z q) D0 v B θ A P a b t u extra)
    (arith:LCGXArithmetic (M:=hb_model_l Z q) extra Ar J idx z o)
    (md:LCSelectorMeta (M:=hb_model_l Z q) ext Top T Qf Jf)
    (ct:(hb_model_l Z q).mem c θ) (oc:(hb_model_l Z q).IsOrdinal c)
    (pc:LCProxyCoding (hb_model_zfc_l Z q) v B A c P a b t u N G U)
    (nf:(hb_model_l Z q).IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q))) N B c)
    (ns:(hb_model_l Z q).IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q))) N B c)
    (resp:GhResponses (M:=hb_model_l Z q) v B P)
    (tags:GhTags (M:=hb_model_l Z q) B a b t u)
    (prog:GhPrograms (hb_model_zf_l Z q) v B c G P a b t u U)
    (od:∀i:Fin 8,Ob_d p ([D,Q,H,len,Clock,c,g,eta].get i).val)
    (go:Ob_d p G.val) (uo:Ob_d p U.val)
    (to':Ob_d p T.val) (qo:Ob_d p Qf.val) (jo:Ob_d p Jf.val)
    (whole:LCGXLarge (hb_model_zfc_l Z q) v B Ar J Q H c len T z o len)
    (source:∀i,(hb_model_l Z q).mem i c→(hb_model_l Z q).mem i eta→
      ∃fc Sel E0,(hb_model_l Z q).mem fc B∧LCSelectorCode (hb_model_zf_l Z q) v B T Qf Jf fc Sel∧
      (hb_model_l Z q).IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q))) Sel B B∧
      LCProxyCodeRank (hb_model_zfc_l Z q) D c fc i∧LCAboveSet (hb_model_zfc_l Z q) D H len Clock fc g E0∧
      LCGXLarge (hb_model_zfc_l Z q) v B Ar J Q H c len T z o E0):
    ∃E code:(hb_model_l Z q).Domain,∃pC:M.Domain,
      LCStrongTarget (hb_model_zfc_l Z q) D Q H len Clock c g eta E∧Ob_d p E.val∧
      (hb_model_l Z q).mem code B∧KPair_d M pC p code.val∧Good 1 S w d T0 pC∧
      (∀r,LCProxySelectedRow (hb_model_zfc_l Z q) D c code r→(hb_model_l Z q).mem r E)∧
      ∀i,(hb_model_l Z q).mem i c→∃r,(hb_model_l Z q).mem r B∧
        LCSelectedFibreMember (hb_model_zfc_l Z q) D c code i r:=by
  let L:=hb_model_l Z q
  let W:=hb_model_zf_l Z q
  let C:=hb_model_zfc_l Z q
  obtain ⟨E,et,eo⟩:=local_strong_target_od Z real ord xr deg pair so do' af pad pkt arith md ct pc od
  have hit:=strong_target_hit C br number zw ow af pad pkt arith md ct pc ns bs bn whole source et
  have one:Good 1 S w d T0 p:=fun fail=>good (vp_ambient_failure_monotone Z 1 S w d T0 p fail)
  have gf r i j (ri:Rd_entry_d r i G) (rj:Rd_entry_d r j G):i=j:=by
    obtain ⟨_,_,x,_,y,_,spl,xi⟩:=(pc.2.1.2 r i).mp ri
    obtain ⟨_,_,x',_,y',_,spl',xj⟩:=(pc.2.1.2 r j).mp rj
    obtain ⟨rfl,rfl⟩:=gh_split_eq W br.1 spl spl'
    exact nf.1.2 x i j xi xj
  have gs i (ic:L.mem i c):∃r,L.mem r B∧Rd_entry_d r i G:=by
    obtain ⟨x',xr',xi⟩:=ns i ic
    obtain ⟨r,rr,spl⟩:=gh_split_pair W br xr' xr'
    exact ⟨r,rr,(pc.2.1.2 r i).mpr ⟨rr,ic,x',xr',x',xr',spl,xi⟩⟩
  have co:Ob_d p c.val:=od 5
  obtain ⟨e,er,safe,hits⟩:=local_partial_cover Z real ord xr deg pair so do' one space vw dd tt br finite
    co go uo eo oc gf gs resp tags prog hit
  have good':Good (1+1) S w d T.val p:=tt.symm ▸ good
  obtain ⟨X,code,Sel,pC,goodTarget,cr,sc,sf,sh,pp,newgood⟩:=
    local_good_program_selector Z 1 real ord xr deg pair so do' vw dd br finite prod inj top ze zw er safe hits
      ⟨co,go,uo,eo,to',qo,jo⟩ good'
  obtain ⟨sound,total⟩:=proxy_selected_safe_hit C br.1 af pad pkt md ct pc sc sf bs bn goodTarget sh
  refine ⟨E,code,pC,et,eo,cr,pp,tt ▸ newgood,sound,?_⟩
  intro i ic
  obtain ⟨r,rr,ri,row⟩:=total i ic
  exact ⟨r,rr,row,D0,ext,v,B,θ,A,P,a,b,t,u,extra,N,G,U,pad,pkt,ct,ic,rr,pc,ri⟩

#print axioms local_actual_strong_program
end UltimateL.RouteCol.LCFD
