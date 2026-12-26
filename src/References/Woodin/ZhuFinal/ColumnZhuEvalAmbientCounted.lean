import ColumnZhuEvalCollapse
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.CountableLimit
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
variable {M:Structure.{0}}(CM:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 4500000

set_predicate ZhuEvalPairValue / zhuEvalPairValue_m (X G p y) in M using I,Z.1 :=
  ⟪∃ a∈G,∃f∈X,kpair0_sat_l(p,a,f)∧∃B∈X,fn0_sat_l(a,B,f)∧
    ∃t∈a,ch_hit_sat_l(a,X,t)∧rd_entry0_sat_l(t,y,f)⟫

include CM in
theorem zhu_eval_pair_value_unique {X G p y y':M.Domain}
    (h:ZhuEvalPairValue X G p y)(h':ZhuEvalPairValue X G p y'):y=y':=by
  obtain ⟨a,ag,f,fx,paf,B,bx,fn,t,ta,ht,ty⟩:=h
  obtain ⟨a',ag',f',fx',paf',B',bx',fn',t',ta',ht',ty'⟩:=h'
  obtain ⟨rfl,rfl⟩:=kpair_injective_l M paf paf'
  obtainₛ A,au:=⟪⋃ a⟫
  have eq: t=t':=(zhu_hit_trace au ht).unique_l Z.1 (zhu_hit_trace au ht')
  subst t'
  exact fn.2.2 t ta y (fn.bound_l ty).2 y' (fn.bound_l ty').2 ty ty'

/-- The genuine evaluated domain is countable in the outer actual
ambient, regardless of how high its pre-collapse ordinal labels are.
Only the actual captured countable X and its actual paired names are
used; no countability of the uncollapsed rank is assumed. -/
theorem zhu_eval_ambient_counted {w X G E:M.Domain}
    (hw:M.IsOmega w)(count:M.CardinalLessOrEqual I X w)
    (gsub:M.MemberSubset G X)(er:∀y,M.mem y E↔ZhuEvalValue X G y)
    (ne:∃y,M.mem y E):
    M.CardinalLessOrEqual I E w:=by
  obtain ⟨D,dp⟩:=ZF.exists_cartesianProduct Z I X X
  have dc:=ZF.countable_product_l I Z hw count count dp
  obtainₛ D₀,dr:=⟪p∈D | ∃ y∈E,ZhuEvalPairValue(X,G,p,y)⟫
  obtain ⟨inc,ii⟩:=ZF.exists_inclusionInjection Z I (fun p hp=>((dr p).mp hp).1)
  obtain ⟨k,ki⟩:=dc
  have d0c:=ZF.exists_compositionInjection Z I ii ki
  have source y (ye:M.mem y E):∃p,M.mem p D₀∧ZhuEvalPairValue X G p y:=by
    obtain ⟨a,ag,f,fx,B,bx,fn,t,ta,ht,ty⟩:=(er y).mp ye
    obtain ⟨p,paf⟩:=I.total a f
    have pd:M.mem p D:=(dp p).mpr ⟨a,gsub a ag,f,fx,paf⟩
    have py:ZhuEvalPairValue X G p y:=⟨a,ag,f,fx,paf,B,bx,fn,t,ta,ht,ty⟩
    exact ⟨p,(dr p).mpr ⟨pd,y,ye,py⟩,py⟩
  obtainₛ (point) F,ff,fr:=⟪p∈D₀ ↦ y∈E | ZhuEvalPairValue(X,G,p,y)⟫ using I
  case value =>
    intro p pp
    obtain ⟨_,y,ye,py⟩:=(dr p).mp pp
    exact ⟨y,ye,py,fun v pv=>zhu_eval_pair_value_unique CM py pv⟩
  have fo:M.IsSetSurjectiveOnto I F D₀ E:=by
    intro y ye
    obtain ⟨p,pp,py⟩:=source y ye
    exact ⟨p,pp,(fr p y).mpr ⟨pp,py⟩⟩
  obtain ⟨y,ye⟩:=ne
  obtain ⟨p,pp,_⟩:=source y ye
  obtain ⟨e,ef,eo⟩:=countable_surjection_zf_l Z d0c ⟨p,pp⟩
  obtain ⟨H,hf,hr⟩:=ZF.exists_compositionFunction Z I ef ff
  have ho:M.IsSetSurjectiveOnto I H w E:=by
    intro t te
    obtain ⟨p',pp',pt⟩:=fo t te
    obtain ⟨i,iw,ip⟩:=eo p' pp'
    exact ⟨i,iw,(hr i t).mpr ⟨iw,p',ip,pt⟩⟩
  obtain ⟨j,jf,_⟩:=ZF.exists_rightInverseInjection_of_surjection_from_ordinal Z I (hw.isOrdinal K) hf ho
  exact ⟨j,jf⟩

theorem zhu_eval_collapse_ambient_counted {w X G E B F:M.Domain}
    (hw:M.IsOmega w)(count:M.CardinalLessOrEqual I X w)
    (gsub:M.MemberSubset G X)(er:∀y,M.mem y E↔ZhuEvalValue X G y)
    (ne:∃y,M.mem y E)(iso:Mc_iso_d E B F):
    M.CardinalLessOrEqual I B w:=by
  obtain ⟨h,hi⟩:=zhu_eval_ambient_counted CM hw count gsub er ne
  obtain ⟨g,gi⟩:=ZF.exists_inverseBijection Z I (iso.bijection_l K)
  exact ZF.exists_compositionInjection Z I gi.1 hi

#print axioms zhu_eval_pair_value_unique
#print axioms zhu_eval_ambient_counted
#print axioms zhu_eval_collapse_ambient_counted
end UltimateL.RouteCol
