import ColumnLCFDTailTransport
import ColumnLCFDStrongNormalityGood
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (C:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- The exact tail rows indexed by (literal stamped clock, proxy rank).
    No row at a nonselected clock or below the moving threshold enters. -/
set_predicate LCGridRow / lcGridRow_m (D H h Good eη e p Past Q) in M using C,Z,I,Z.1 :=
  ⟪∃a α j c g η pre,kpair0_sat_l(p,a,α)∧a∈Good∧LCProxyPriorClock(H,j,a,c)∧VpGrowRestriction(pre,H,j)∧
    rd_entry0_sat_l(a,g,h)∧LCProxyEtaRank(D,c,eη,η)∧α∈η∧(g=α∨g∈α)∧
    LCProxyPastSet(D,pre,h,Good,eη,e,Past)∧LCProxyFibreSet(D,c,e,α,Q)⟫
set_predicate LCGridBoundary / lcGridBoundary_m (h p) in M :=
  ⟪∃a α,kpair0_sat_l(p,a,α)∧rd_entry0_sat_l(a,α,h)⟫

include C in
theorem proxy_eta_bound {D c code η:M.Domain} (h:LCProxyEtaRank C D c code η):η=c∨M.mem η c:=by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,h⟩:=h
  rcases h with ⟨_,eq⟩|⟨_,rank⟩
  · exact .inl (Z.1.eq_of_same_members _ _ eq)
  · exact .inr (proxy_rank_mem C rank)

include C in
theorem grid_row_read {φ:UnarySchema 3} {Pack θ R w Ar J D h Good eη e p a α Past Q:M.Domain}
    (T:FixedReflection C φ Pack θ R w Ar J)
    (sub:M.MemberSubset Good T.κ) (pair:KPair_d M p a α):
    LCGridRow C D T.H h Good eη e p Past Q↔M.mem a Good∧
      ∃j,M.mem j T.len∧∃s:StampedStage C T.Q θ R T.P T.F T.H T.len T.κ j,a=s.a∧
        ∃g η,Rd_entry_d a g h∧LCProxyEtaRank C D s.c eη η∧M.mem α η∧(M.SameMembers g α∨M.mem g α)∧
          LCProxyPastSet C D s.pre h Good eη e Past∧LCProxyFibreSet C D s.c e α Q:=by
  refine ⟨?_,?_⟩
  · rintro ⟨a',α',j,c,g,η,pre,pa,ag,prior,restr,ga,er,ae,ge,past,fib⟩
    obtain ⟨rfl,rfl⟩:=I.injective pair pa
    have jj:=proxy_prior_index C T prior
    obtain ⟨s⟩:=T.stage j jj
    have aθ:=T.oθ.transitive T.κ T.kθ a (sub a ag)
    obtain ⟨rfl,rfl⟩:=(proxy_prior_stage C T jj s aθ).mp prior
    obtain rfl:=restriction_same C restr s.prev
    exact ⟨ag,j,jj,s,rfl,g,η,ga,er,ae,ge,past,fib⟩
  · rintro ⟨ag,j,jj,s,rfl,g,η,ga,er,ae,ge,past,fib⟩
    exact ⟨s.a,α,j,s.c,g,η,s.pre,pair,ag,(proxy_prior_stage C T jj s s.aθ).mpr ⟨rfl,rfl⟩,s.prev,ga,er,ae,ge,past,fib⟩

include C in
theorem grid_row_unique {φ:UnarySchema 3} {Pack θ R w Ar J D h Good eη e p P Q P' Q' Clock:M.Domain}
    (T:FixedReflection C φ Pack θ R w Ar J)
    (sub:M.MemberSubset Good T.κ)
    (cf:M.IsSetInjectionFromTo I Clock T.len T.κ)
    (cs:LCClockFunction (L:=M) T.H T.len T.κ Clock)
    (l:LCGridRow C D T.H h Good eη e p P Q) (r:LCGridRow C D T.H h Good eη e p P' Q'):
    P=P'∧Q=Q':=by
  obtain ⟨a,α,j,c,g,η,pre,pair,ag,prior,restr,ga,er,ae,ge,past,fib⟩:=l
  have jj:=proxy_prior_index C T prior
  obtain ⟨s⟩:=T.stage j jj
  have aθ:=T.oθ.transitive T.κ T.kθ a (sub a ag)
  obtain ⟨rfl,rfl⟩:=(proxy_prior_stage C T jj s aθ).mp prior
  obtain rfl:=restriction_same C restr s.prev
  obtain ⟨_,k,kk,t,eq,g',η',ga',er',ae',ge',past',fib'⟩:=(grid_row_read C T sub pair).mp r
  have ja:=clock_entry_exact C T cf cs jj s
  have ka:Rd_entry_d k s.a Clock:=eq.symm ▸ clock_entry_exact C T cf cs kk t
  obtain rfl:=cf.2 j k s.a ja ka
  have preEq:=restriction_same C s.prev t.prev
  obtain ⟨_,cEq,_⟩:=stamped_at_unique C T.hf.1 s.at' t.at'
  exact ⟨Z.1.eq_of_same_members _ _ fun r=>(past r).trans (preEq.symm ▸ (past' r).symm),
    Z.1.eq_of_same_members _ _ fun r=>(fib r).trans (cEq.symm ▸ (fib' r).symm)⟩

/- Actual earlier-tail read on the prefix using the *full* g and Good.
    These are the same past rows as the reflected restricted parameters. -/
include C in
theorem earlier_tail_full_prefix_read {φ:UnarySchema 3} {D0 θ R w Ar J D h Good eη e r i:M.Domain}
    (T:FixedReflection C φ D0 θ R w Ar J)
    (t:StampedStage C T.Q θ R T.P T.F T.H T.len T.κ i)
    (sub:M.MemberSubset Good T.κ):
    LCProxyEarlierTail C D t.pre h Good eη e r↔
      ∃j,M.mem j i∧∃_jj:M.mem j T.len,∃s:StampedStage C T.Q θ R T.P T.F T.H T.len T.κ j,M.mem s.a Good∧
        ∃g η α,Rd_entry_d s.a g h∧LCProxyEtaRank C D s.c eη η∧M.mem α η∧
          (M.SameMembers g α∨M.mem g α)∧LCProxyFibreMember C D s.c e α r:=by
  refine ⟨?_,?_⟩
  · rintro ⟨j,a,c,g,η,α,prior,ag,ga,er,ae,ge,mem⟩
    obtain ⟨ji,p⟩:=(proxy_prior_prefix C T t).mp prior
    have jj:=proxy_prior_index C T p
    obtain ⟨s⟩:=T.stage j jj
    obtain ⟨rfl,rfl⟩:=(proxy_prior_stage C T jj s (T.oθ.transitive T.κ T.kθ a (sub a ag))).mp p
    exact ⟨j,ji,jj,s,ag,g,η,α,ga,er,ae,ge,mem⟩
  · rintro ⟨j,ji,jj,s,sg,g,η,α,ga,er,ae,ge,mem⟩
    exact ⟨j,s.a,s.c,g,η,α,(proxy_prior_prefix C T t).mpr ⟨ji,(proxy_prior_stage C T jj s s.aθ).mpr ⟨rfl,rfl⟩⟩,
      sg,ga,er,ae,ge,mem⟩

#print axioms proxy_eta_bound
#print axioms grid_row_read
#print axioms grid_row_unique
#print axioms earlier_tail_full_prefix_read
end UltimateL.RouteCol.LCFD
