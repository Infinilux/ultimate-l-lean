import ColumnLCFDStrongNormalityReads
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (C:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

include C in
theorem proxy_prior_index {φ:UnarySchema 3} {D θ R w Ar J j a c:M.Domain}
    (T:FixedReflection C φ D θ R w Ar J)
    (prior:LCProxyPriorClock (M:=M) T.H j a c):M.mem j T.len:=by
  obtain ⟨_,_,_,⟨v,jv,_⟩,_,_⟩:=prior
  exact T.hf.input_mem_of_pairMember jv

include C in
theorem earlier_tail_top_read {φ:UnarySchema 3} {D0 θ R w Ar J D h Good eη e r:M.Domain}
    (T:FixedReflection C φ D0 θ R w Ar J)
    (sub:M.MemberSubset Good T.κ):
    LCProxyEarlierTail C D T.H h Good eη e r↔
      ∃j,M.mem j T.len∧∃s:StampedStage C T.Q θ R T.P T.F T.H T.len T.κ j,M.mem s.a Good∧
        ∃g η α,Rd_entry_d s.a g h∧LCProxyEtaRank C D s.c eη η∧M.mem α η∧
          (M.SameMembers g α∨M.mem g α)∧LCProxyFibreMember C D s.c e α r:=by
  refine ⟨?_,?_⟩
  · rintro ⟨j,a,c,g,η,α,prior,ag,ga,er,ae,ge,mem⟩
    have jj:=proxy_prior_index C T prior
    obtain ⟨s⟩:=T.stage j jj
    obtain ⟨rfl,rfl⟩:=(proxy_prior_stage C T jj s (T.oθ.transitive T.κ T.kθ a (sub a ag))).mp prior
    exact ⟨j,jj,s,ag,g,η,α,ga,er,ae,ge,mem⟩
  · rintro ⟨j,jj,s,sg,g,η,α,ga,er,ae,ge,mem⟩
    exact ⟨j,s.a,s.c,g,η,α, (proxy_prior_stage C T jj s s.aθ).mpr ⟨rfl,rfl⟩,sg,ga,er,ae,ge,mem⟩

include C in
theorem earlier_tail_prefix_read {φ:UnarySchema 3} {D0 θ R w Ar J D h h' Good Good' eη e r i:M.Domain}
    (T:FixedReflection C φ D0 θ R w Ar J)
    (ii:M.mem i T.len) (t:StampedStage C T.Q θ R T.P T.F T.H T.len T.κ i)
    (sub:M.MemberSubset Good T.κ)
    (hr:M.IsRestrictionOf I h' h t.a)
    (gr:∀α,M.mem α Good'↔M.mem α t.a∧M.mem α Good):
    LCProxyEarlierTail C D t.pre h' Good' eη e r↔
      ∃j,M.mem j i∧∃_jj:M.mem j T.len,∃s:StampedStage C T.Q θ R T.P T.F T.H T.len T.κ j,M.mem s.a Good∧
        ∃g η α,Rd_entry_d s.a g h∧LCProxyEtaRank C D s.c eη η∧M.mem α η∧
          (M.SameMembers g α∨M.mem g α)∧LCProxyFibreMember C D s.c e α r:=by
  refine ⟨?_,?_⟩
  · rintro ⟨j,a,c,g,η,α,prior,ag,ga,er,ae,ge,mem⟩
    obtain ⟨ji,p⟩:=(proxy_prior_prefix C T t).mp prior
    have jj:=proxy_prior_index C T p
    obtain ⟨s⟩:=T.stage j jj
    have ag':= ((gr a).mp ag).2
    obtain ⟨rfl,rfl⟩:=(proxy_prior_stage C T jj s (T.oθ.transitive T.κ T.kθ a (sub a ag'))).mp p
    exact ⟨j,ji,jj,s,ag',g,η,α,((hr.2 s.a g).mp ga).2,er,ae,ge,mem⟩
  · rintro ⟨j,ji,jj,s,sg,g,η,α,ga,er,ae,ge,mem⟩
    have aLt:=stage_clock_increasing C T ji jj ii s t
    exact ⟨j,s.a,s.c,g,η,α,(proxy_prior_prefix C T t).mpr ⟨ji,(proxy_prior_stage C T jj s s.aθ).mpr ⟨rfl,rfl⟩⟩,
      (gr s.a).mpr ⟨aLt,sg⟩,(hr.2 s.a g).mpr ⟨aLt,ga⟩,er,ae,ge,mem⟩

#print axioms earlier_tail_top_read
#print axioms earlier_tail_prefix_read
end UltimateL.RouteCol.LCFD
