import ColumnLCFDGXRankedCertificate
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (C:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate LCGXRankedChoice / lcGXRankedChoice_m (D w R Ar J z o F Q H c len d0 L r) in M using C,Z,I,Z.1 :=
  ⟪r∈R∧LCQuery(Q,H,c,r)∧∀n∈w,Fn0_d(n,R,L)→LCGXPrefixLegal(Q,H,c,L)→
    ∃p,LCGXPrefixCode(w,R,Ar,J,p,n,L)∧
      ∀i∈len,∀e b U pre,LCAt(H,i,e,b,U)→VpGrowRestriction(pre,H,i)→r∈U→
        d0∈U∧∀v,LCGXRankedOutput(D,pre,w,R,Ar,J,z,o,F,p,n,v)→v∈U⟫

theorem gx_ranked_choice_exists {w R θ A P a b t u extra Ar J idx z o F L n D Pack c d:M.Domain}
    (T:FixedReflection C mixed_schema Pack θ R w Ar J)
    (real:Baire_d I w R) (prod:M.IsCartesianProduct I Ar w w)
    (inj:M.IsSetInjectionFromTo I J Ar w)
    (pack:LCProgramPacket (M:=M) D w R θ A P a b t u extra)
    (arith:LCGXArithmetic (M:=M) extra Ar J idx z o) (zw:M.mem z w)
    (fr:M.mem F R) (nw:M.mem n w) (ct:M.mem c θ)
    (dr:M.mem d R) (dq:LCQuery (M:=M) T.Q T.H c d)
    (lf:M.IsSetFunctionFromTo I L n R)
    (deck:∀q,M.mem q R→∃r,M.mem r R∧∀H k,M.mem H T.X→M.mem k θ→
      (mixed_schema.denote (⟨fun i=>[H,k,Pack].get i,fun _=>Pack⟩:Env M 3) r↔
        ∀s,M.mem s R→∀v,M.mem v R→GhSplit Z w v q s→
          Formula.satisfies (⟨fun i=>[v,H,k,D].get i,fun _=>D⟩:Env M 4) ranked_child_formula→
          mixed_schema.denote (⟨fun i=>[H,k,Pack].get i,fun _=>Pack⟩:Env M 3) s))
    (left:∀i σ,LCGXScopedWinner C D T.H F i z σ→∀r x y,M.mem r R→
      GhSplit Z w r x y→Gm_follows_d I true w σ r→∃A,LCGXWin (M:=M) w R Ar J T.Q T.H c T.len A x y)
    (right:∀i σ,LCGXScopedWinner C D T.H F i o σ→∀r x y,M.mem r R→
      GhSplit Z w r x y→Gm_follows_d I false w σ r→∃A,¬LCGXWin (M:=M) w R Ar J T.Q T.H c T.len A x y):
    ∃r,LCGXRankedChoice C D w R Ar J z o F T.Q T.H c T.len d L r:=by
  by_cases good:LCGXPrefixLegal (M:=M) T.Q T.H c L
  · obtain ⟨p,pr⟩:=gx_prefix_code_exists C real prod inj nw dr lf
    have pre:∀i,M.mem i n→LCGXColumnGood (M:=M) w R Ar J T.Q T.H c p i:=
      fun i in' r rr read=>good i r ((pr.2 i in' r rr).mp read)
    obtain ⟨r,rr,rq,cert⟩:=gx_ranked_certificate C T real prod inj pack arith zw fr pr.1 nw ct dr dq deck pre left right
    refine ⟨r,rr,rq,fun n' _ nL _=>?_⟩
    obtain rfl:=nL.domain_eq_l Z.1 (fn0_of_function_l K lf)
    refine ⟨p,pr,fun i ii e b U pre at' res ru=>?_⟩
    obtain ⟨s⟩:=T.stage i ii
    obtain ⟨_,_,eq⟩:=stamped_at_unique C T.hf.1 at' s.at'
    have preEq:pre=s.pre:=Z.1.eq_of_same_members _ _ fun z=>by
      constructor
      · intro zpre
        obtain ⟨j0,v0,pair⟩:=res.1 z zpre
        obtain ⟨p0,pair',zp⟩:=(s.prev.2 j0 v0).mpr ((res.2 j0 v0).mp ⟨z,pair,zpre⟩)
        exact kpair_unique_l M Z.1 pair' pair ▸ zp
      · intro zpre
        obtain ⟨j0,v0,pair⟩:=s.prev.1 z zpre
        obtain ⟨p0,pair',zp⟩:=(res.2 j0 v0).mpr ((s.prev.2 j0 v0).mp ⟨z,pair,zpre⟩)
        exact kpair_unique_l M Z.1 pair' pair ▸ zp
    obtain ⟨dU,all⟩:=cert i ii s (eq ▸ ru)
    exact ⟨eq.symm ▸ dU,fun v out=>eq.symm ▸ all v (preEq ▸ out)⟩
  · exact ⟨d,dr,dq,fun _ _ _ h=>(good h).elim⟩

#print axioms gx_ranked_choice_exists
end UltimateL.RouteCol.LCFD
