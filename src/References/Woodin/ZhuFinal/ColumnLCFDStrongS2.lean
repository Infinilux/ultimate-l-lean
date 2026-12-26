import ColumnLCFDStrongGoodOD
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (C:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- The semantic second-disjointness point, independent of the
particular query code used to prove it large. The current and
earlier clock values are actual ordinals below the terminal clock. -/
set_predicate LCStrongS2Point / lcStrongS2Point_m (D H κ h Good eη e i) in M using C,Z,I,Z.1 :=
  ⟪∃a∈κ,∃c,LCProxyPriorClock(H,i,a,c)∧∀j∈i,∀b proxy val η α η' β r,
    (LCProxyPriorClock(H,j,b,proxy)∧b∈Good∧rd_entry0_sat_l(b,val,h)∧
      LCProxyEtaRank(D,proxy,eη,η)∧α∈η∧(val=α∨val∈α)∧LCProxyFibreMember(D,proxy,e,α,r)∧
      LCProxyEtaRank(D,c,eη,η')∧β∈η')→¬LCProxyFibreMember(D,c,e,β,r)⟫

set_predicate LCStrongS2Set / lcStrongS2Set_m (D H κ h Good eη e Gstage S2) in M using C,Z,I,Z.1 :=
  ⟪∀i,i∈S2↔i∈Gstage∧LCStrongS2Point(D,H,κ,h,Good,eη,e,i)⟫

theorem strong_s2_exists (D H κ h Good eη e Gstage:M.Domain):
    ∃S2,LCStrongS2Set C D H κ h Good eη e Gstage S2:=by
  obtainₛ S2,sr:=⟪i∈Gstage | LCStrongS2Point(D,H,κ,h,Good,eη,e,i)⟫
  exact ⟨S2,sr⟩

include C in
theorem strong_s2_point_of_reflection {φ:UnarySchema 3} {Pack θ R w Ar J D h h' Good Good' eη e i:M.Domain}
    (T:FixedReflection C φ Pack θ R w Ar J)
    (ii:M.mem i T.len)
    (t:StampedStage C T.Q θ R T.P T.F T.H T.len T.κ i)
    (sub:M.MemberSubset Good T.κ)
    (hr:M.IsRestrictionOf I h' h t.a)
    (gr:∀v,M.mem v Good'↔M.mem v t.a∧M.mem v Good)
    (joint:LCProxyDisjoint C D t.pre t.c h' Good' eη e):
    LCStrongS2Point C D T.H T.κ h Good eη e i:=by
  refine ⟨t.a,t.aκ,t.c,(proxy_prior_stage C T ii t t.aθ).mpr ⟨rfl,rfl⟩,?_⟩
  intro j ji b proxy val η α η' β r hyp
  obtain ⟨prior,gb,ga,er,ae,ge,loc,er',be⟩:=hyp
  have jj: M.mem j T.len:=(T.oθ.mem T.lt).transitive i ii j ji
  obtain ⟨s⟩:=T.stage j jj
  have bt:M.mem b θ:=T.oθ.transitive T.κ T.kθ b (sub b gb)
  obtain ⟨rfl,rfl⟩:=(proxy_prior_stage C T jj s bt).mp prior
  exact strong_disjoint_reflected C T ii jj ji t s sub hr gr joint gb ga er ae ge loc er' be

include C in
theorem strong_s2_point_read {φ:UnarySchema 3} {Pack θ R w Ar J D h Good eη e i j val η η' α β r:M.Domain}
    (T:FixedReflection C φ Pack θ R w Ar J)
    (ii:M.mem i T.len) (jj:M.mem j T.len) (ji:M.mem j i)
    (t:StampedStage C T.Q θ R T.P T.F T.H T.len T.κ i)
    (s:StampedStage C T.Q θ R T.P T.F T.H T.len T.κ j)
    (point:LCStrongS2Point C D T.H T.κ h Good eη e i)
    (sg:M.mem s.a Good) (ga:Rd_entry_d s.a val h) (er:LCProxyEtaRank C D s.c eη η)
    (ae:M.mem α η) (ge:M.SameMembers val α∨M.mem val α) (loc:LCProxyFibreMember C D s.c e α r)
    (er':LCProxyEtaRank C D t.c eη η') (be:M.mem β η'):
    ¬LCProxyFibreMember C D t.c e β r:=by
  obtain ⟨a,ak,c,prior,disj⟩:=point
  have at':M.mem a θ:=T.oθ.transitive T.κ T.kθ a ak
  obtain ⟨_,rfl⟩:=(proxy_prior_stage C T ii t at').mp prior
  exact disj j ji s.a s.c val η α η' β r
    ⟨(proxy_prior_stage C T jj s s.aθ).mpr ⟨rfl,rfl⟩,sg,ga,er,ae,ge,loc,er',be⟩

#print axioms strong_s2_exists
#print axioms strong_s2_point_of_reflection
#print axioms strong_s2_point_read
end UltimateL.RouteCol.LCFD
