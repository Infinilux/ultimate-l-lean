import ColumnLCFDStrongSourceReaders
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_option maxHeartbeats 30000000
section
variable {q p S w d T0:M.Domain}
local notation "L" => hb_model_l Z q
local notation "W" => hb_model_zf_l Z q
local notation "C" => hb_model_zfc_l Z q
local notation "I0" => kp_pair_l (ZF.modelsKP W)
variable (src:LocalStrongSource Z q p S w d T0)

/-- Actual Claim A and Claim B of LCFD 5.32, consuming exactly the
Step-1 comparison winners. All stage sets are semantic sets in the
same original stopped run; the actual e1 is a single tail program. -/
theorem local_claimAB {R x pη:M.Domain}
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
    ∃e e1 Good2 S2:(hb_model_l Z q).Domain,∃p1:M.Domain,
      (hb_model_l Z q).mem e src.B∧(hb_model_l Z q).mem e1 src.B∧KPair_d M p1 pη e.val∧Good 1 S w d T0 p1∧
      (hb_model_l Z q).MemberSubset Good2 src.T.κ∧Ob_d p1 Good2.val∧Ob_d p1 S2.val∧
      LCGXLarge C src.v src.B src.Ar src.J src.T.Q src.T.H c src.T.len src.Tfin src.z src.o S2∧
      (∀i,(hb_model_l Z q).mem i src.T.len→∀s:StampedStage C src.T.Q src.θ src.B src.T.P src.T.F src.T.H src.T.len src.T.κ i,
        (hb_model_l Z q).mem s.a Good2↔(hb_model_l Z q).mem i S2)∧
      ClaimCLocal C src.T src.D h Good2 eη e e1∧
      ClaimCReflect C src.T src.D src.extra c h Good2 Good2 src.Tfin src.z src.o claimC_missing_schema∧
      ClaimCReflect C src.T src.D src.extra c h Good2 Good2 src.Tfin src.z src.o claimC_read_schema:=by
  have lift {a:M.Domain} (h:Ob_d p a):Ob_d pη a:=ob_trans_l Z old h
  have oc:=src.hart.1.mem ct
  have co:=strong_source_ordinal_od Z (q:=q) (p':=pη) oc
  have eb:=proxy_eta_bound C etaRank
  have oeta: (hb_model_l Z q).IsOrdinal eta:=eb.elim (fun eq=>eq.symm ▸ oc) (fun et=>oc.mem et)
  have etaO:=strong_source_ordinal_od Z (q:=q) (p':=pη) oeta
  obtain ⟨N,G,U,pc,prog,no,go,uo⟩:=local_proxy_coding_od Z real ord xr deg pair so do' src.af src.adom ct
    ⟨lift src.vo,lift src.bo,co,lift src.ao,lift src.po,lift src.aO,lift src.bO,lift src.tO,lift src.uO⟩
  obtain ⟨nf,ns⟩:=src.rows c N pc.1 ⟨src.T.κ,ck⟩
  obtain ⟨Target,e,p1,target,tarO,eR,pp,good1,safe,hit⟩:=
    local_actual_strong_program Z real ord xr deg pair so do' good space src.vw src.dd src.tt src.real src.finite
      src.num src.ze src.zw src.ow src.qfProd src.jfInj src.top src.topSub src.topNonempty src.af src.pad
      src.packet src.arith src.md ct oc pc nf ns src.resp src.tags prog
      (Fin.cases (lift src.dO) (Fin.cases (lift src.qo) (Fin.cases (lift src.ho) (Fin.cases (lift src.lenO)
       (Fin.cases (lift src.clockO) (Fin.cases co (Fin.cases ho (Fin.cases etaO (fun i=>i.elim0)))))))))
      go uo (lift src.to') (lift src.qfO) (lift src.jfO) (source_claim_whole Z src ct) source
  have oldη:Ob_d p1 pη:=(ordered_pair_ob Z pp).1
  have old1:Ob_d p1 p:=ob_trans_l Z oldη old
  have e1O:Ob_d p1 e.val:=(ordered_pair_ob Z pp).2
  have so1:Ob_d p1 S:=ob_trans_l Z oldη so
  have do1:Ob_d p1 d:=ob_trans_l Z oldη do'
  have lift1 {a:M.Domain} (h:Ob_d p a):Ob_d p1 a:=ob_trans_l Z old1 h
  have oldLift {a:M.Domain} (h:Ob_d pη a):Ob_d p1 a:=ob_trans_l Z oldη h
  have unique c' (ct':(hb_model_l Z q).mem c' src.θ) η η' (l:LCProxyEtaRank C src.D c' eη η) (r:LCProxyEtaRank C src.D c' eη η'):η=η':=
    proxy_eta_unique_native C src.real src.finite src.af src.rows src.pad src.packet src.arith src.md
      src.topSub src.topNonempty src.ne ct' l r
  obtain ⟨X,_,longLarge,long⟩:=gx_long_proxy_large C
    (D:=src.D) (P:=src.P) (a:=src.a) (b:=src.b) (t:=src.t) (u:=src.u)
    src.T src.real src.prod src.inj src.ctx ct ck er src.finite
      (src.normals proxy_long_formula proxy_long_closed (by simp [strong_tests]))
  have etaSub:(hb_model_l Z q).MemberSubset eta c:=eb.elim (fun eq=>fun i ie=>eq ▸ ie) (fun et=>oc.transitive eta et)
  obtain ⟨B,_,coverLarge,cover⟩:=gx_selected_coverage_large C src.T src.real src.prod src.inj
    src.pad src.packet ct er eR etaRank
    (fun i ie=>by obtain ⟨r,rr,fib⟩:=hit i (etaSub i ie);exact ⟨r,rr,fib⟩)
    src.finite (src.normals selected_coverage_formula selected_coverage_closed (by simp [strong_tests]))
  obtain ⟨S1,first,S1O⟩:=local_strong_first_od Z real ord xr deg pair so1 do1
    (Fin.cases (lift1 src.dO) (Fin.cases (lift1 src.ho) (Fin.cases (lift1 src.lenO) (Fin.cases (lift1 src.κO)
      (Fin.cases (oldLift ho) (Fin.cases (oldLift eO) (Fin.cases e1O (fun i=>i.elim0))))))))
  obtain ⟨V1,pay1,det1⟩:=source_claim_determinacy Z src real ord xr deg pair so1 do1 old1 good1 space ct S1O
  have countedDeck:=strong_deck_instruction_old W src.pad counted_child_formula counted_child_closed
    (src.instrs (parameter_deck_formula counted_child_formula counted_child_closed)
      (parameter_deck_closed counted_child_formula counted_child_closed) (by simp [strong_tests]))
  have firstLarge:=gx_strong_first_large C src.T src.real src.prod src.inj src.packet src.arith src.zw src.ow src.ne ct
    src.trueReal (src.trueQuery c ct) src.finite src.num countedDeck longLarge lessLarge coverLarge
    (fun i ix s=>(long i ix s).1) less cover (fun i ii s η η' l r=>unique s.c s.cθ η η' l r) first pay1 det1
  obtain ⟨Bad,badread,badO⟩:=local_strong_bad_od Z real ord xr deg pair so1 do1
    (Fin.cases (lift1 src.dO) (Fin.cases (lift1 src.ho) (Fin.cases (oldLift co) (Fin.cases (oldLift ho)
      (Fin.cases (oldLift eO) (Fin.cases e1O (Fin.cases (oldLift etaO) (Fin.cases S1O (fun i=>i.elim0)))))))))
  have badNot:=gx_strong_bad_not_large C src.T src.real src.prod src.inj src.pad src.packet src.arith src.md
    src.zw src.ow src.ne ct ck eR src.trueReal (src.trueQuery c ct) src.finite src.num src.ctx pc
    src.clockInj src.clockSpec hf safe target badread
    (src.instrs selected_child_formula selected_child_closed (by simp [strong_tests]))
  obtain ⟨Gstage,Good,gr,gsub,gread,gclock,disj⟩:=strong_good_clock_exists C src.T src.clockInj src.clockSpec
    (fun η h=>unique c ct η eta h etaRank) badread
  obtain ⟨GstageO,GoodO⟩:=local_strong_good_od Z real ord xr deg pair so1 do1 S1O badO
    (lift1 src.κO) (lift1 src.clockO) gr gread
  obtain ⟨Vb,payb,detb⟩:=source_claim_determinacy Z src real ord xr deg pair so1 do1 old1 good1 space ct badO
  obtain ⟨Vg,payg,detg⟩:=source_claim_determinacy Z src real ord xr deg pair so1 do1 old1 good1 space ct GstageO
  have three:=source_claim_three Z src ct
  have glarge:=gx_good_large C three firstLarge (fun i ib=>firstLarge.1 i ((badread i).mp ib).1) badNot gr payb detb payg detg
  obtain ⟨v,vr,spl⟩:=gh_split_pair W src.real er eR
  have truth:claimA_schema.denote (⟨fun i=>[src.T.κ,c,v,src.extra,src.T.H,src.D,Good,Good].get i,fun _=>src.D⟩:Env L 8) h:=
    (claimA_schema_read C src.real src.pad src.packet eR er spl).mpr disj
  obtain ⟨Br,refLarge,ref⟩:=source_claim_joint_reflect Z src real ord xr deg pair so1 do1 old1 good1 space ct hf
    gsub gsub (oldLift ho) GoodO GoodO claimA_schema (by simp [strong_tests]) v vr truth
  have refRead:∀i,(hb_model_l Z q).mem i Br→∀s:StampedStage C src.T.Q src.θ src.B src.T.P src.T.F src.T.H src.T.len src.T.κ i,
      ∃h' Good',(hb_model_l Z q).IsRestrictionOf I0 h' h s.a∧(∀a,(hb_model_l Z q).mem a Good'↔(hb_model_l Z q).mem a s.a∧(hb_model_l Z q).mem a Good)∧
        LCProxyDisjoint C src.D s.pre s.c h' Good' eη e:=by
    intro i ib s
    obtain ⟨h',Good',E2',hr,gr',truth'⟩:=ref i ib s
    exact ⟨h',Good',hr,gr',(claimA_schema_read C src.real src.pad src.packet eR er spl).mp truth'⟩
  have s2od :∀X:(hb_model_l Z q).Domain,Ob_d p1 X.val→∃S2,LCStrongS2Set C src.D src.T.H src.T.κ h Good eη e X S2∧Ob_d p1 S2.val:=by
    intro X xo
    exact local_strong_s2_od Z real ord xr deg pair so1 do1
      (Fin.cases (lift1 src.dO) (Fin.cases (lift1 src.ho) (Fin.cases (lift1 src.κO) (Fin.cases (oldLift ho)
       (Fin.cases GoodO (Fin.cases (oldLift eO) (Fin.cases e1O (Fin.cases xo (fun i=>i.elim0)))))))))
  obtain ⟨S2',s2',s2'O⟩:=s2od src.T.len (lift1 src.lenO)
  obtain ⟨S2,s2,s2O⟩:=s2od Gstage GstageO
  obtain ⟨Vs',pays',dets'⟩:=source_claim_determinacy Z src real ord xr deg pair so1 do1 old1 good1 space ct s2'O
  obtain ⟨Vs,pays,dets⟩:=source_claim_determinacy Z src real ord xr deg pair so1 do1 old1 good1 space ct s2O
  obtain ⟨_,sLarge⟩:=gx_strong_s2_large C src.T three gsub glarge refLarge refRead s2' s2 pays' dets' pays dets
  obtain ⟨Good2,gsub2,gread2,gclock2⟩:=clock_subset_exists C src.T src.clockInj src.clockSpec (X:=S2)
  have Good2O:=local_clock_subset_od Z real ord xr deg pair so1 do1 (lift1 src.κO) (lift1 src.clockO) s2O gread2
  obtain ⟨coverage,cross⟩:=grid_cover_cross C src.T first gr s2 gclock gclock2
  obtain ⟨Product,Power,X0,B0,P0,Q0,τ,F,B',P',Q',pProd,pPow,xsub,pf,qf,tab,norm⟩:=
    tail_grid_data C src.T src.real src.pad src.packet src.ctx gsub2 src.clockInj src.clockSpec hf.1
      coverage unique cross
  obtain ⟨xo,bo,po,qo⟩:=local_tail_grid_od Z real ord xr deg pair so1 do1
    (Fin.cases (lift1 src.dO) (Fin.cases (lift1 src.ho) (Fin.cases (oldLift ho) (Fin.cases Good2O
      (Fin.cases (oldLift eO) (Fin.cases e1O (fun i=>i.elim0))))))) pf qf tab
  obtain ⟨τO,fo,bo',po',qo'⟩:=local_tail_normalized_od Z real ord xr deg pair so1 do1 xo bo po qo
    norm.inj norm.onto norm.data norm.rank norm.br norm.pr norm.qr
  obtain ⟨V,pay,det⟩:=local_tail_determinacy Z real ord xr deg pair so1 do1 good1 space src.vw src.dd src.tt src.real
    (Fin.cases (lift1 src.vo) (Fin.cases (lift1 src.bo) (Fin.cases τO (Fin.cases po' (Fin.cases qo'
       (Fin.cases bo' (Fin.cases (lift1 src.po) (Fin.cases (lift1 src.aO) (Fin.cases (lift1 src.bO)
       (Fin.cases (lift1 src.tO) (Fin.cases (lift1 src.uO) (fun i=>i.elim0))))))))))))
  obtain ⟨e1,e1R,safe1,hit1⟩:=tail_computation C norm.data src.real src.tags src.finite src.resp pay det
  have local':ClaimCLocal C src.T src.D h Good2 eη e e1:=
    fun i ii s sg=>grid_last_at_stage C src.T src.pad src.packet gsub2 hf.1 coverage unique tab norm safe1 hit1 ii s sg
  exact ⟨e,e1,Good2,S2,p1,eR,e1R,pp,good1,gsub2,Good2O,s2O,sLarge,gclock2,local',
    source_claim_joint_reflect Z src real ord xr deg pair so1 do1 old1 good1 space ct hf gsub2 gsub2
      (oldLift ho) Good2O Good2O claimC_missing_schema (by simp [strong_tests]),
    source_claim_joint_reflect Z src real ord xr deg pair so1 do1 old1 good1 space ct hf gsub2 gsub2
      (oldLift ho) Good2O Good2O claimC_read_schema (by simp [strong_tests])⟩

end
#print axioms local_claimAB
end UltimateL.RouteCol.LCFD
