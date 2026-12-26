import AvgTreeProductRecode

namespace UltimateL.RouteCol.AvgTree
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.RouteOrdGame UltimateL.Sealing.Measure
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 3500000

set_predicate AvgLexKernel / avgLexKernel_m (w Q F T S) in M using J,Z.1 :=
  ⟪∀s,s∈S↔s∈F∧∃b,Formula.satisfies_isFunctionFromTo_iff(b,w,Q)∧
       Branch_d(F,T,b)∧s⊆b⟫
set_predicate AvgLexCandidate / avgLexCandidate_m (w S j s t α) in M using J,Z.1 :=
  ⟪t∈S∧∃u,fseq_end_sat_l(w,t,s,u)∧rd_entry0_sat_l(u,α,j)⟫
set_predicate AvgLexStep / avgLexStep_m (w Ω S j s t) in M using Z,Z.1,J :=
  ⟪∃α∈Ω,AvgLexCandidate(w,S,j,s,t,α)∧
    ∀β∈α,¬∃v∈S,AvgLexCandidate(w,S,j,s,v,β)⟫

/-- True next prefix of a full branch, retaining the same literal
    past and the actual next letter. -/
theorem avg_lex_prefix_step {w Q b s n u:M.Domain}
    (hw:M.IsOmega w)(nw:M.mem n w)(bf:M.IsSetFunctionFromTo J b w Q)
    (sf:M.IsSetFunctionFromTo J s n Q)(sb:M.MemberSubset s b)(nu:Rd_entry_d n u b):
    ∃m t,M.mem m w∧M.IsSetFunctionFromTo J t m Q∧M.MemberSubset t b∧Fseq_end_d J w t s u:=by
  obtain ⟨m,step,mw⟩:=hw.1.2 n nw
  obtain ⟨t,tf,ct,_⟩:=ds_prefix_l J Z hw bf mw
  have cs:=(ds_restrict_iff_l J sf bf.1).mpr sb
  have sub:=ds_prefix_mono_l J sf tf.1 cs ct (fun k kn=>(step k).mpr (.inl kn))
  have rs:=(ds_restrict_iff_l J sf tf.1).mpr sub
  have last:=(ct.2 n u).mpr ⟨step.predecessor_mem,nu⟩
  let o:=hw.isOrdinal K
  exact ⟨m,t,mw,tf,(ds_restrict_iff_l J tf bf.1).mp ct,m,n,
    ⟨⟨mw,⟨o.mem mw,tf.1,tf.2.1⟩⟩,nw,step,⟨nw,⟨o.mem nw,sf.1,sf.2.1⟩⟩,rs,last⟩⟩

theorem avg_lex_candidate_unique {w S j s t v α Q Ω:M.Domain}
    (inj:M.IsSetInjectionFromTo J j Q Ω)
    (a:AvgLexCandidate Z w S j s t α)(b:AvgLexCandidate Z w S j s v α):t=v:=by
  obtain ⟨_,u,e,ua⟩:=a
  obtain ⟨_,u',e',u'a⟩:=b
  obtain rfl:=inj.2 u u' α ua u'a
  exact fseq_end_rebuild_l J Z.1 e e'

theorem avg_lex_successor {w Ω Q F T j:M.Domain}
    (hw:M.IsOmega w)(ord:M.IsOrdinal Ω)(inj:M.IsSetInjectionFromTo J j Q Ω)
    (fs:Fseq_space_d J w Q F):
    ∃S N,AvgLexKernel Z w Q F T S∧M.IsSetFunctionFromTo J N S S∧
      ∀s t,Rd_entry_d s t N↔M.mem s S∧AvgLexStep Z w Ω S j s t:=by
  obtainₛ S,kernel:=⟪s∈F | ∃b,Formula.satisfies_isFunctionFromTo_iff(b,w,Q)∧
      Branch_d(F,T,b)∧s⊆b⟫ using J
  have cand s (ss:M.mem s S):∃α,M.mem α Ω∧∃t,M.mem t S∧AvgLexCandidate Z w S j s t α:=by
    obtain ⟨sF,b,bf,bt,sb⟩:=(kernel s).mp ss
    obtain ⟨n,nw,sf⟩:=(fs s).mp sF
    obtain ⟨u,uq,nu⟩:=bf.2.2 n nw
    obtain ⟨α,aΩ,ua⟩:=inj.1.2.2 u uq
    obtain ⟨m,t,mw,tf,tb,e⟩:=avg_lex_prefix_step Z hw nw bf sf sb nu
    have ts:=(kernel t).mpr ⟨(fs t).mpr ⟨m,mw,tf⟩,b,bf,bt,tb⟩
    exact ⟨α,aΩ,t,ts,ts,u,e,ua⟩
  have minimal s (ss:M.mem s S):∃t,M.mem t S∧AvgLexStep Z w Ω S j s t:=by
    obtainₛ D,read:=⟪α∈Ω | ∃t∈S,AvgLexCandidate(w,S,j,s,t,α)⟫ using J
    obtain ⟨a,ao,ac⟩:=cand s ss
    obtain ⟨α,ad,least⟩:=KP.mem_minimal_exists_d K ⟨a,(read a).mpr ⟨ao,ac⟩⟩
    obtain ⟨aΩ,t,ts,tc⟩:=(read α).mp ad
    exact ⟨t,ts,α,aΩ,tc,fun β βα bad=>least β ((read β).mpr ⟨ord.transitive α aΩ β βα,bad⟩) βα⟩
  obtainₛ (point) N,nf,law:=⟪s∈S ↦ t∈S | AvgLexStep(w,Ω,S,j,s,t)⟫ using J
  case unique=>
    intro s ss t v tm vm
    obtain ⟨α,αΩ,tc,tLeast⟩:=tm
    obtain ⟨β,βΩ,vc,vLeast⟩:=vm
    rcases ord.compare_eq_l Z.1 αΩ βΩ with rfl|ab|ba
    · exact avg_lex_candidate_unique Z inj tc vc
    · exact (vLeast α ab ⟨t,tc.1,tc⟩).elim
    · exact (tLeast β ba ⟨v,vc.1,vc⟩).elim
  case bound=>
    intro s t ss tm
    obtain ⟨α,_,tc,_⟩:=tm
    exact tc.1
  exact ⟨S,N,kernel,nf,law⟩

#print axioms avg_lex_prefix_step
#print axioms avg_lex_candidate_unique
#print axioms avg_lex_successor
end UltimateL.RouteCol.AvgTree
