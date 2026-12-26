import AvgTreeProjectionDown
namespace UltimateL.RouteCol.AvgTree
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 3000000

/-- Canonical genuine local branches selected over an arbitrary base
set, not by a choice of one branch for each degree. -/
theorem avg_branch_array {w Λ Y F A Kt x:M.Domain}
    (hw:M.IsOmega w)(ord:M.IsOrdinal Λ)
    (yp:M.IsCartesianProduct J Y w Λ)(fs:Fseq_space_d J w Y F)
    (kt:M.IsSetFunction J Kt)
    (hit:∀d,M.mem d A→∃t,Rd_entry_d d t Kt∧Tp_projection_d J w w Y F t x):
    ∃W C,M.IsFunctionSpace J W w Y∧M.IsSetFunctionFromTo J C A W∧
      ∀d b,Rd_entry_d d b C↔M.mem d A∧∃t,Rd_entry_d d t Kt∧GhChartLeftmost Z w Y F t x b:=by
  obtain ⟨W,space⟩:=ZF.exists_functionSpace Z J w Y
  obtainₛ (point) C,cf,cr:=⟪d∈A ↦ b∈W | ∃t,rd_entry0_sat_l(d,t,Kt)∧
    GhChartLeftmost(w,Y,F,t,x,b)⟫ using J
  case value=>
    intro d da
    obtain ⟨t,dt,h⟩:=hit d da
    obtain ⟨b,left⟩:=gh_chart_leftmost_exists Z hw ord yp fs h
    refine ⟨b,(space b).mpr left.1.1,⟨t,dt,left⟩,?_⟩
    rintro b' ⟨t',dt',left'⟩
    have e:=kt.2 d t' t dt' dt
    subst t'
    exact gh_chart_leftmost_unique Z hw ord yp left left'
  exact ⟨W,C,space,cf,cr⟩

-- A fixed ordinal default is used outside the chosen measure-one set.
set_predicate AvgPickValue / avgPickValue_m (A C i z d v) in M using Z.1 :=
  ⟪(d∈A∧∃b p a,rd_entry0_sat_l(d,b,C)∧rd_entry0_sat_l(i,p,b)∧kpair0_sat_l(p,a,v))∨
    (d∉A∧v=z)⟫

theorem avg_pick_total {w Λ Y A W C i z d:M.Domain}
    (yp:M.IsCartesianProduct J Y w Λ)(space:M.IsFunctionSpace J W w Y)
    (cf:M.IsSetFunctionFromTo J C A W)(iw:M.mem i w)(zΛ:M.mem z Λ):
    ∃v,M.mem v Λ∧AvgPickValue A C i z d v:=by
  by_cases da:M.mem d A
  · obtain ⟨b,bW,db⟩:=cf.2.2 d da
    obtain ⟨p,pY,ip⟩:=((space b).mp bW).2.2 i iw
    obtain ⟨a,_,v,vΛ,pv⟩:=(yp p).mp pY
    exact ⟨v,vΛ,.inl ⟨da,b,p,a,db,ip,pv⟩⟩
  · exact ⟨z,zΛ,.inr ⟨da,fun _=>Iff.rfl⟩⟩

theorem avg_pick_unique {w Y A W C i z d u v:M.Domain}
    (space:M.IsFunctionSpace J W w Y)(cf:M.IsSetFunctionFromTo J C A W)
    (h:AvgPickValue A C i z d u)(g:AvgPickValue A C i z d v):u=v:=by
  rcases h with ⟨da,b,p,a,db,ip,pu⟩|⟨na,eq⟩
  · rcases g with ⟨_,b',p',a',db',ip',pv⟩|⟨bad,_⟩
    · have eq:=cf.1.2 d b' b db' db
      subst b'
      have eqp:=((space b).mp (cf.output_mem_of_pairMember db)).1.2 i p' p ip' ip
      subst p'
      exact (kpair_injective_l M pu pv).2
    · exact (bad da).elim
  · rcases g with ⟨bad,_⟩|⟨_,eq'⟩
    · exact (na bad).elim
    · exact Z.1.eq_of_same_members _ _ (fun a=>(eq a).trans (eq' a).symm)

theorem avg_section_array {w Λ Y D A W C X z:M.Domain}
    (yp:M.IsCartesianProduct J Y w Λ)(space:M.IsFunctionSpace J W w Y)
    (cf:M.IsSetFunctionFromTo J C A W)(zΛ:M.mem z Λ)
    (sects:∀f,M.mem f X↔M.IsSetFunctionFromTo J f D Λ):
    ∃H,M.IsSetFunctionFromTo J H w X∧∀i f,Rd_entry_d i f H→
      ∀d v,Rd_entry_d d v f→AvgPickValue A C i z d v:=by
  obtainₛ (point) H,hf,hr:=⟪i∈w ↦ f∈X | fn0_sat_l(D,Λ,f)∧∀d v,rd_entry0_sat_l(d,v,f)→AvgPickValue(A,C,i,z,d,v)⟫ using J
  case value=>
    intro i iw
    obtainₛ (point) f,ff,fr:=⟪d∈D ↦ v∈Λ | AvgPickValue(A,C,i,z,d,v)⟫ using J
    case value=>
      intro d _
      obtain ⟨v,vΛ,vl⟩:=avg_pick_total Z yp space cf iw zΛ (d:=d)
      exact ⟨v,vΛ,vl,fun u ul=>avg_pick_unique Z (i:=i) (z:=z) (d:=d) space cf vl ul⟩
    refine ⟨f,(sects f).mpr ff,⟨fn0_of_function_l K ff,fun d v dv=>((fr d v).mp dv).2⟩,?_⟩
    rintro g ⟨gff,gl⟩
    have gf:=fn0_function_l K gff
    apply Eq.symm
    exact gf.1.1.eq_of_pairMember_iff Z.1 ff.1.1 (fun d v=>⟨fun dv=>by
      obtain ⟨u,_,du⟩:=ff.2.2 d (gf.input_mem_of_pairMember dv)
      exact avg_pick_unique Z space cf ((fr d u).mp du).2 (gl d v dv) ▸ du,
      fun dv=>by
        obtain ⟨u,_,du⟩:=gf.2.2 d (ff.input_mem_of_pairMember dv)
        exact avg_pick_unique Z space cf (gl d u du) ((fr d v).mp dv).2 ▸ du⟩)
  exact ⟨H,hf,fun i f h=>((hr i f).mp h).2.2⟩

#print axioms avg_branch_array
#print axioms avg_section_array
end UltimateL.RouteCol.AvgTree
