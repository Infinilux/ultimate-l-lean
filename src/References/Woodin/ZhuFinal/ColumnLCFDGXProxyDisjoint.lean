import ColumnLCFDGXProxyCommonLarge
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (C:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- Strong-normality 5.32, Claim A subclaim: an actual counterstrategy
  to the no-overlap assertion would have a common play with the strategy
  in an overlapping proxy row. The rank comparison conflict is the
  literal reflected singleton-code comparison; no local-to-global
  program inclusion is postulated. -/
theorem gx_proxy_disjoint_subclaim {w R θ A P a b t u extra Ar J idx z o e D Pack c d0 Tfin N G U Bad:M.Domain}
    (T:FixedReflection C mixed_schema Pack θ R w Ar J)
    (real:Baire_d I w R) (prod:M.IsCartesianProduct I Ar w w)
    (inj:M.IsSetInjectionFromTo I J Ar w)
    (pack:LCProgramPacket (M:=M) D w R θ A P a b t u extra)
    (arith:LCGXArithmetic (M:=M) extra Ar J idx z o)
    (zw:M.mem z w) (ow:M.mem o w) (ne:z≠o) (ct:M.mem c θ) (er:M.mem e R)
    (dr:M.mem d0 R) (dq:LCQuery (M:=M) T.Q T.H c d0)
    (space:Fseq_space_d I w w Tfin) (number:Gs_number_d I w Tfin idx)
    (ctx:CoherentContext C θ R T.P T.H T.len T.κ A)
    (pc:LCProxyCoding C w R A c P a b t u N G U)
    (deck:∀q,M.mem q R→∃r,M.mem r R∧∀H k,M.mem H T.X→M.mem k θ→
      (mixed_schema.denote (⟨fun i=>[H,k,Pack].get i,fun _=>Pack⟩:Env M 3) r↔
        ∀s,M.mem s R→∀v,M.mem v R→GhSplit Z w v q s→
          Formula.satisfies (⟨fun i=>[v,H,k,D].get i,fun _=>D⟩:Env M 4) proxy_child_formula→
          mixed_schema.denote (⟨fun i=>[H,k,Pack].get i,fun _=>Pack⟩:Env M 3) s))
    (safe:∀r β x fc wc,LCProxyMessage C w R G U c e r β x fc wc→
      ∃B,LCGXWitnessCode C w R Ar J T.Q T.H c T.len Tfin idx z o B wc)
    (bad:∀i,M.mem i T.len→∀s:StampedStage C T.Q θ R T.P T.F T.H T.len T.κ i,
      M.mem d0 s.U→M.mem i Bad→∀N' G' U',LCProxyCoding C w R A s.c P a b t u N' G' U'→
      ∃r α β x fc wc,LCProxyMessage C w R G' U' s.c e r α x fc wc∧
        LCProxyMessage C w R G U c e r β x fc wc∧
        ∃B,LCGXWitnessCode C w R Ar J T.Q T.H c T.len Tfin idx z o B wc∧¬M.mem i B):
    ¬LCGXLarge C w R Ar J T.Q T.H c T.len Tfin z o Bad:=by
  intro large
  obtain ⟨bc,bcode⟩:=gx_witness_code_exists C real number zw ow large
  obtain ⟨F,fr,split⟩:=gh_split_pair Z real er bcode.1
  have winSrc role σ (row:LCProxyStrategy C D c F role σ):
      ∃B,LCGXWinner C w R Ar J T.Q T.H c T.len Tfin z o B role σ:=by
    rcases (proxy_strategy_read C real pack arith ctx.af er bcode.1 split pc).mp row with h|⟨r,β,x,fc,wc,msg,code⟩
    · exact ⟨Bad,proxy_role_code_read C real bcode h⟩
    · obtain ⟨B,bc⟩:=safe r β x fc wc msg
      exact ⟨B,proxy_role_code_read C real bc code⟩
  obtain ⟨i,ii,s,du,common⟩:=gx_proxy_common_large C T real prod inj pack arith zw ne ct fr dr dq space deck winSrc
  obtain ⟨N',G',U',pc',_⟩:=proxy_coding_exists C (P:=P) (a:=a) (b:=b) (t:=t) (u:=u) ctx.ad s.cθ
  have localRead (role σ:M.Domain):=proxy_strategy_read C (role:=role) (σ:=σ) real pack arith ctx.af er bcode.1 split pc'
  have topRead (role σ:M.Domain):=proxy_strategy_read C (role:=role) (σ:=σ) real pack arith ctx.af er bcode.1 split pc
  obtain ⟨role,σ,code,win⟩:=proxy_witness_role_exists C bcode
  have ib:=common role σ Bad ((topRead role σ).mpr (.inl code)) ((localRead role σ).mpr (.inl code)) win
  obtain ⟨r,α,β,x,fc,wc,lmsg,tmsg,B,bc',conflict⟩:=bad i ii s du ib N' G' U' pc'
  obtain ⟨role',σ',code',win'⟩:=proxy_witness_role_exists C bc'
  exact conflict (common role' σ' B ((topRead role' σ').mpr (.inr ⟨r,β,x,fc,wc,tmsg,code'⟩))
    ((localRead role' σ').mpr (.inr ⟨r,α,x,fc,wc,lmsg,code'⟩)) win')

#print axioms gx_proxy_disjoint_subclaim
end UltimateL.RouteCol.LCFD
