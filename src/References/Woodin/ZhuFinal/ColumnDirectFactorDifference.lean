import ColumnDirectFactorChoice
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker
open UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2500000

theorem vp_factor_difference_section {D F B V X a f g:M.Domain}
    (ff:M.IsSetFunctionFromTo J F D B) (secs:RelSectionSet D F V X)
    (cover:∀d C,Rd_entry_d d C F→M.MemberSubset C V)
    (tr:∀d C,Rd_entry_d d C F→M.TransitiveSet C)
    (localOD:∀d C v,Rd_entry_d d C F→M.mem v C→∃p,KPair_d M p a d∧Ob_d p v)
    (fx:M.mem f X) (gx:M.mem g X) :
    ∃h,M.mem h X∧∀d u t v,Rd_entry_d d u f→Rd_entry_d d t g→Rd_entry_d d v h→u≠t→
      (M.mem v u↔¬M.mem v t) := by
  have fs:=(secs f).mp fx
  have gs:=(secs g).mp gx
  have fn:=fn0_function_l K fs.1
  have gn:=fn0_function_l K gs.1
  obtainₛ W,wr:=⟪D ∪ V⟫
  obtainₛ P,_rel,rd:=⟪d,v ∈ W | d∈D∧v∈V∧∃u t,rd_entry0_sat_l(d,u,f)∧rd_entry0_sat_l(d,t,g)∧
    ((u=t∧v=u)∨(u≠t∧(v∈u↔¬v∈t)))⟫ using J
  have exists' d C (dC:Rd_entry_d d C F):∃v,M.mem v C∧Rd_entry_d d v P:=by
    have dd:=ff.input_mem_of_pairMember dC
    obtain ⟨u,uV,du⟩:=fn.2.2 d dd
    obtain ⟨t,tV,dt⟩:=gn.2.2 d dd
    have uc:=fs.2 d C u dC du
    have tc:=gs.2 d C t dC dt
    by_cases eq:u=t
    · exact ⟨u,uc,(rd d u).mpr ⟨(wr d).mpr (.inl dd),(wr u).mpr (.inr uV),dd,uV,u,t,du,dt,.inl ⟨eq,rfl⟩⟩⟩
    have diff:∃v,M.mem v u↔¬M.mem v t:=by
      apply Classical.byContradiction
      intro none
      apply eq
      apply Z.1.eq_of_same_members
      intro v
      by_cases hu:M.mem v u <;> by_cases ht:M.mem v t
      · exact iff_of_true hu ht
      · exact False.elim (none ⟨v,iff_of_true hu ht⟩)
      · exact False.elim (none ⟨v,iff_of_false hu (fun no=>no ht)⟩)
      · exact iff_of_false hu ht
    obtain ⟨v,mem⟩:=diff
    have vC:M.mem v C:=by
      by_cases vt:M.mem v t
      · exact tr d C dC t tc v vt
      · exact tr d C dC u uc v (mem.mpr vt)
    have vv:=cover d C dC v vC
    exact ⟨v,vC,(rd d v).mpr ⟨(wr d).mpr (.inl dd),(wr v).mpr (.inr vv),dd,vv,u,t,du,dt,.inr ⟨eq,mem⟩⟩⟩
  obtain ⟨h,hx,hr⟩:=vp_factor_section_choice Z ff secs cover localOD exists'
  refine ⟨h,hx,?_⟩
  intro d u t v du dt dv ne
  obtain ⟨_,_,_,_,u',t',du',dt',disj⟩:=(rd d v).mp (hr d v dv)
  obtain rfl:=fn.1.2 d u' u du' du
  obtain rfl:=gn.1.2 d t' t dt' dt
  exact disj.elim (fun h=>(ne h.1).elim) And.right

#print axioms vp_factor_difference_section
end UltimateL.RouteCol

