import ColumnLCFDGXCertificate
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (C:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate LCGXPrefixCode / lcGXPrefixCode_m (w R Ar J p n L) in M :=
  ⟪p∈R∧∀i∈n,∀r∈R,VpSequenceRead(w,Ar,J,p,i,r)↔rd_entry0_sat_l(i,r,L)⟫
set_predicate LCGXPrefixLegal / lcGXPrefixLegal_m (Q H c L) in M :=
  ⟪∀i r,rd_entry0_sat_l(i,r,L)→LCQuery(Q,H,c,r)⟫

theorem gx_prefix_code_exists {w R Ar J L n d:M.Domain}
    (real:Baire_d I w R) (prod:M.IsCartesianProduct I Ar w w)
    (inj:M.IsSetInjectionFromTo I J Ar w) (nw:M.mem n w) (dr:M.mem d R)
    (lf:M.IsSetFunctionFromTo I L n R):
    ∃p,LCGXPrefixCode (M:=M) w R Ar J p n L:=by
  obtainₛ (point) F,ff,fr:=⟪i∈w ↦ r∈R | (i∈n∧rd_entry0_sat_l(i,r,L))∨(i∉n∧r=d)⟫ using I
  case value =>
    intro i iw
    by_cases h:M.mem i n
    · obtain ⟨r,rr,ir⟩:=lf.2.2 i h
      exact ⟨r,rr,.inl ⟨h,ir⟩,fun s sr=>sr.elim (fun sr=>lf.1.2 i r s ir sr.2) (fun sr=>(sr.1 h).elim)⟩
    · exact ⟨d,dr,.inr ⟨h,rfl⟩,fun s sr=>sr.elim (fun sr=>(h sr.1).elim) (fun sr=>sr.2.symm)⟩
  obtain ⟨p,pr,read⟩:=vp_real_sequence_code Z real prod inj ff
  refine ⟨p,pr,fun i in' r rr=>?_⟩
  have iw:=(real.1.isOrdinal K).transitive n nw i in'
  exact (read i r iw rr).symm.trans ⟨fun h=>((fr i r).mp h).2.elim And.right (fun h=>(h.1 in').elim),
    fun h=>(fr i r).mpr ⟨iw,.inl ⟨in',h⟩⟩⟩

set_predicate LCGXCertChoice / lcGXCertChoice_m (w R Ar J idx z o F Q H c len L r) in M using C,Z,I,Z.1 :=
  ⟪r∈R∧LCQuery(Q,H,c,r)∧∀n∈w,Fn0_d(n,R,L)→LCGXPrefixLegal(Q,H,c,L)→
    ∃p,LCGXPrefixCode(w,R,Ar,J,p,n,L)∧
      ∀i∈len,∀e b U,LCAt(H,i,e,b,U)→r∈U→
        ∀v,LCGXCountedOutput(w,R,Ar,J,idx,z,o,F,p,n,v)→v∈U⟫

theorem gx_cert_choice_exists {w R θ A P a b t u extra Ar J idx z o F L n D Pack c d:M.Domain}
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
          Formula.satisfies (⟨fun i=>[v,H,k,D].get i,fun _=>D⟩:Env M 4) counted_child_formula→
          mixed_schema.denote (⟨fun i=>[H,k,Pack].get i,fun _=>Pack⟩:Env M 3) s))
    (left:∀σ,LCGXFamilyRow C w R Ar J idx z o F z σ→∀r x y,M.mem r R→
      GhSplit Z w r x y→Gm_follows_d I true w σ r→∃A,LCGXWin (M:=M) w R Ar J T.Q T.H c T.len A x y)
    (right:∀σ,LCGXFamilyRow C w R Ar J idx z o F o σ→∀r x y,M.mem r R→
      GhSplit Z w r x y→Gm_follows_d I false w σ r→∃A,¬LCGXWin (M:=M) w R Ar J T.Q T.H c T.len A x y):
    ∃r,LCGXCertChoice C w R Ar J idx z o F T.Q T.H c T.len L r:=by
  by_cases good:LCGXPrefixLegal (M:=M) T.Q T.H c L
  · obtain ⟨p,pr⟩:=gx_prefix_code_exists C real prod inj nw dr lf
    have pre:∀i,M.mem i n→LCGXColumnGood (M:=M) w R Ar J T.Q T.H c p i:=
      fun i in' r rr read=>good i r ((pr.2 i in' r rr).mp read)
    obtain ⟨r,rr,rq,cert⟩:=gx_counted_certificate C T real prod inj pack arith zw fr pr.1 nw ct deck pre left right
    refine ⟨r,rr,rq,fun n' _ nL _=>?_⟩
    obtain rfl:=nL.domain_eq_l Z.1 (fn0_of_function_l K lf)
    refine ⟨p,pr,fun i ii e b U at' ru v out=>?_⟩
    obtain ⟨s⟩:=T.stage i ii
    obtain ⟨_,_,eq⟩:=stamped_at_unique C T.hf.1 at' s.at'
    exact eq.symm ▸ cert i ii s (eq ▸ ru) v out
  · exact ⟨d,dr,dq,fun _ _ _ h=>(good h).elim⟩

#print axioms gx_prefix_code_exists
#print axioms gx_cert_choice_exists
end UltimateL.RouteCol.LCFD
