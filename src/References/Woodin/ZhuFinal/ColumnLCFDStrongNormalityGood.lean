import ColumnLCFDStrongNormalityConflict
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (C:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

include C in
theorem clock_entry_exact {φ:UnarySchema 3} {Pack θ R w Ar J Clock i:M.Domain}
    (T:FixedReflection C φ Pack θ R w Ar J)
    (cf:M.IsSetInjectionFromTo I Clock T.len T.κ)
    (cs:LCClockFunction (L:=M) T.H T.len T.κ Clock)
    (ii:M.mem i T.len) (s:StampedStage C T.Q θ R T.P T.F T.H T.len T.κ i):
    Rd_entry_d i s.a Clock:=by
  obtain ⟨a,ak,ia⟩:=cf.1.2.2 i ii
  obtain ⟨L,lr,clk⟩:=cs.2 i ii a ia
  obtain rfl:=restriction_same C lr s.prev
  obtain rfl:=clock_compare C T.oθ (T.oθ.transitive T.κ T.kθ a ak) s.aθ clk s.clock
  exact ia

theorem clock_subset_exists {φ:UnarySchema 3} {Pack θ R w Ar J Clock X:M.Domain}
    (T:FixedReflection C φ Pack θ R w Ar J)
    (cf:M.IsSetInjectionFromTo I Clock T.len T.κ)
    (cs:LCClockFunction (L:=M) T.H T.len T.κ Clock):
    ∃E,M.MemberSubset E T.κ∧(∀a,M.mem a E↔M.mem a T.κ∧∃i,M.mem i X∧Rd_entry_d i a Clock)∧
      ∀i,M.mem i T.len→∀s:StampedStage C T.Q θ R T.P T.F T.H T.len T.κ i,
        M.mem s.a E↔M.mem i X:=by
  obtainₛ E,er:=⟪a∈T.κ | ∃i∈X,rd_entry0_sat_l(i,a,Clock)⟫
  refine ⟨E,fun a ae=>((er a).mp ae).1,er,?_⟩
  intro i ii s
  have ia:=clock_entry_exact C T cf cs ii s
  refine (er s.a).trans ⟨?_,fun ix=>⟨s.aκ,i,ix,ia⟩⟩
  rintro ⟨_,j,jx,ja⟩
  obtain rfl:=cf.2 i j s.a ia ja
  exact jx

/-- The literal good clock set from the first disjointness subclaim.
    The native formula of Claim A at the terminal history is now true. -/
theorem strong_good_clock_exists {φ:UnarySchema 3} {Pack θ R w Ar J D Clock h c eη e eta S1 Bad:M.Domain}
    (T:FixedReflection C φ Pack θ R w Ar J)
    (cf:M.IsSetInjectionFromTo I Clock T.len T.κ)
    (cs:LCClockFunction (L:=M) T.H T.len T.κ Clock)
    (etaUnique:∀η,LCProxyEtaRank C D c eη η→η=eta)
    (badread:∀i,M.mem i Bad↔M.mem i S1∧LCStrongBadPoint C D T.H c h eη e eta i):
    ∃Gstage Good,(∀i,M.mem i Gstage↔M.mem i S1∧¬M.mem i Bad)∧M.MemberSubset Good T.κ∧
      (∀a,M.mem a Good↔M.mem a T.κ∧∃i,M.mem i Gstage∧Rd_entry_d i a Clock)∧
      (∀i,M.mem i T.len→∀s:StampedStage C T.Q θ R T.P T.F T.H T.len T.κ i,
        M.mem s.a Good↔M.mem i Gstage)∧LCProxyDisjoint C D T.H c h Good eη e:=by
  obtainₛ Gstage,gr:=⟪i∈S1 | i∉Bad⟫
  obtain ⟨Good,sub,read,clock⟩:=clock_subset_exists C T cf cs (X:=Gstage)
  refine ⟨Gstage,Good,gr,sub,read,clock,?_⟩
  intro r prev η α et ae current
  obtain rfl:=etaUnique η et
  obtain ⟨j,jj,s,sg,g,en,β,ga,er,be,ge,loc⟩:=(earlier_tail_top_read C T sub).mp prev
  obtain ⟨js,nb⟩:=(gr j).mp ((clock j jj s).mp sg)
  exact nb ((badread j).mpr ⟨js,s.a,s.c,g,en,β,α,r,(proxy_prior_stage C T jj s s.aθ).mpr ⟨rfl,rfl⟩,
    ga,er,be,ge,ae,loc,current⟩)

/-- The reflected instance of Claim A enforces disjointness with the
    unchanged earlier-stage rows (not an independently selected chart). -/
theorem strong_disjoint_reflected {φ:UnarySchema 3} {Pack θ R w Ar J D h h' Good Good' eη e i j r g η η' α β:M.Domain}
    (T:FixedReflection C φ Pack θ R w Ar J)
    (ii:M.mem i T.len) (jj:M.mem j T.len) (ji:M.mem j i)
    (t:StampedStage C T.Q θ R T.P T.F T.H T.len T.κ i)
    (s:StampedStage C T.Q θ R T.P T.F T.H T.len T.κ j)
    (sub:M.MemberSubset Good T.κ)
    (hr:M.IsRestrictionOf I h' h t.a)
    (gr:∀v,M.mem v Good'↔M.mem v t.a∧M.mem v Good)
    (joint:LCProxyDisjoint C D t.pre t.c h' Good' eη e)
    (sg:M.mem s.a Good) (ga:Rd_entry_d s.a g h) (er:LCProxyEtaRank C D s.c eη η)
    (ae:M.mem α η) (ge:M.SameMembers g α∨M.mem g α)
    (local':LCProxyFibreMember C D s.c e α r)
    (er':LCProxyEtaRank C D t.c eη η') (be:M.mem β η'):
    ¬LCProxyFibreMember C D t.c e β r:=by
  exact joint r ((earlier_tail_prefix_read C T ii t sub hr gr).mpr ⟨j,ji,jj,s,sg,g,η,α,ga,er,ae,ge,local'⟩)
    η' β er' be

#print axioms clock_subset_exists
#print axioms strong_good_clock_exists
#print axioms strong_disjoint_reflected
end UltimateL.RouteCol.LCFD
