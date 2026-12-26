import ColumnLCFDGXClockInjection
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF LargeCardinal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
open YesMetaZFC.Model.Forcing.Internal
variable {M:Structure.{0}} (C:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

theorem actual_clock_measurable {w D κ U f:M.Domain}
    (hw:M.IsOmega w) (oκ:M.IsOrdinal κ)
    (ultra:Maximal_d D U) (cc:FilterZF.Cc_d w D U)
    (np:∀i,M.mem i D→∃A,M.mem A U∧¬M.mem i A)
    (complete:Ed_complete_d κ D U) (fi:M.IsSetInjectionFromTo I f D κ):
    Measurable_d I κ:=by
  have fn:=fn0_of_function_l K fi.1
  obtain ⟨V,push,maxV⟩:=ed_push_measure_l Z ultra fn
  have vc:=ed_push_complete_l Z ultra.1 fn push complete
  have vcc:=gh_push_cc Z push fn cc
  have nonp:Ed_nonprincipal_d V:=by
    intro i A sing av
    obtain ⟨_,B,bu,pull⟩:=(push A).mp av
    obtain ⟨x,xb⟩:=ultra.2.1 B bu
    obtain ⟨xd,j,ja,xj⟩:=(pull x).mp xb
    have ji:j=i:=(sing j).mp ja
    subst j
    obtain ⟨C',cu,nx⟩:=np x xd
    obtain ⟨L,lu,lb,lc⟩:=ultra.1.2.2.2 B C' bu cu
    obtain ⟨y,yl⟩:=ultra.2.1 L lu
    obtain ⟨_,j,ja,yj⟩:=(pull y).mp (lb y yl)
    have ji:j=i:=(sing j).mp ja
    subst j
    exact nx (fi.2 y x i yj xj ▸ lc y yl)
  have vnp i (ik:M.mem i κ):∃A,M.mem A V∧¬M.mem i A:=by
    obtain ⟨s,sr⟩:=KP.exists_singleton K i
    obtainₛ A,ar:=⟪j∈κ | j∉s⟫
    obtain ⟨P,pow⟩:=ZF.exists_powerSet Z κ
    have ss:M.MemberSubset s κ:=fun j js=>((sr j).mp js).symm ▸ ik
    exact ⟨A,(maximal_decides_d K pow maxV ss ar).resolve_left (nonp i s sr),
      fun ia=>((ar i).mp ia).2 ((sr i).mpr rfl)⟩
  obtain ⟨μ,oμ,le,fail,min⟩:=least_failed_cover C oκ vnp
  have eq:μ=κ:=by
    rcases le with eq|mk
    · exact eq
    · obtain ⟨F,ff,fr⟩:=fail
      obtain ⟨A,au,ar⟩:=vc μ mk F ff
      obtain ⟨x,xa⟩:=maxV.2.1 A au
      obtain ⟨i,im,B,bv,ib,nx⟩:=fr x ((ar x).mp xa).1
      exact (nx (((ar x).mp xa).2 i im B bv ib)).elim
  subst μ
  have card:=least_failure_cardinal C oκ fail min
  have wk:=failure_not_counted C hw vcc maxV.1.2.1 oκ fail
  exact ⟨card,w,V,hw,wk,maxV,nonp,vc⟩

#print axioms actual_clock_measurable
end UltimateL.RouteCol.LCFD
