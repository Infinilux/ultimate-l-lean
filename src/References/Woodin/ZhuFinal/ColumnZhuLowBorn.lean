import ColumnZhuActualPrefixAdvance

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 3900000

set_predicate ZhuCollapsedLowHit / zhu_collapsed_low_hit_m (X F W Q K) in M satisfies zhu_collapsed_low_hit_read :=
  ⟪K⊆W ∧ ∀ q∈W,q∈K↔
    ∃ p∈X,p∈Q ∧ (∃ t∈p,ch_hit_sat_l(p,X,t)) ∧ rd_entry0_sat_l(p,q,F)⟫

/-- Object-language membership in the union of actual bounded low
tower forcing extensions. All indices and name supports are real
objects, and accepted sets are uniquely the original captured hits. -/
set_predicate ZhuLowBorn / zhu_low_born_m (w η X W F y) in M using I satisfies zhu_low_born_read :=
  ⟪∃ i∈w,∃ j∈w,i∈j ∧ ∃ δ V ε D Q,
    rd_entry0_sat_l(i,δ,η) ∧ rd_entry0_sat_l(j,ε,η) ∧
    v_sat_l(δ,V) ∧ v_sat_l(ε,D) ∧ (∀ p,p∈Q↔Ct_cond_d(w,V,p)) ∧
    ∃ Q0∈W,∃ D0∈W,rd_entry0_sat_l(Q,Q0,F)∧rd_entry0_sat_l(D,D0,F)∧
    ∃ K,ZhuCollapsedLowHit(X,F,W,Q,K)∧∃ S∈D0,∃ τ∈S,
      Supp_d(Q0,S)∧Nv_value_d(K,S,τ,y)⟫

variable {w η C A : M.Domain} {Φ : List Lr_formula}

/-- Each actual low background member has a true bounded source
name and hence a single literal object-language birth. -/
theorem zhu_low_stage_born
    {S : ZhuFiniteAdequateCapture CM w η C A Φ} {i j : M.Domain}
    {si : ZhuCapturedStage CM w η S.X i ⟨⟨w,S.omegaIn⟩⟩}
    {sj : ZhuCapturedStage CM w η S.X j ⟨⟨w,S.omegaIn⟩⟩}
    (iw : M.mem i w) (jw : M.mem j w) (ij : M.mem i j)
    (B : ZhuActualLowStage CM S si sj.rankSet)
    {y : M.Domain} (hy : M.mem y B.data.base.Y) :
    ZhuLowBorn CM w η S.X S.W0 S.F0 y := by
  obtain ⟨D0,τ,sd,ts,ss,v⟩ := B.data.mem_value CM hy
  have sub : M.MemberSubset B.K S.W0 := fun q hq=>by
    obtain ⟨p,_,pq⟩ := (B.hits q).mp hq
    exact (S.F0iso.function.bound_l pq).2
  refine ⟨i,iw,j,jw,ij,si.delta,si.rankSet,sj.delta,sj.rankSet,si.conditions,si.edge,sj.edge,si.rank,sj.rank,si.carrier,
    B.Q,(S.F0iso.function.bound_l B.qEdge).2,B.D,(S.F0iso.function.bound_l B.rankEdge).2,B.qEdge,B.rankEdge,
    B.K,⟨sub,?_⟩,D0,sd,τ,ts,ss,v⟩
  intro q qw
  exact (B.hits q).trans ⟨fun ⟨p,h,pe⟩=>⟨p,h.2.1,h.1,h.2.2,pe⟩,
    fun ⟨p,px,pq,h,pe⟩=>⟨p,⟨pq,px,h⟩,pe⟩⟩

/-- Conversely every such birth is in a genuine low background from
the SAME evaluated hull, no external name or arbitrary chart choice. -/
theorem zhu_low_born_stage
    (S : ZhuFiniteAdequateCapture CM w η C A Φ) (hw : M.IsOmega w)
    {L : M.Domain} (fn : M.IsSetFunctionFromTo I η w L)
    (woodin : ∀ i δ,Rd_entry_d i δ η→Woodin_d I δ)
    (inc : ∀ i j δ ε,M.SuccessorOf j i→Rd_entry_d i δ η→Rd_entry_d j ε η→M.mem δ ε)
    {y : M.Domain} (born : ZhuLowBorn CM w η S.X S.W0 S.F0 y) :
    ∃ i j,∃ si : ZhuCapturedStage CM w η S.X i ⟨⟨w,S.omegaIn⟩⟩,
    ∃ sj : ZhuCapturedStage CM w η S.X j ⟨⟨w,S.omegaIn⟩⟩,
    M.mem i w∧M.mem j w∧M.mem i j∧
    ∃ B : ZhuActualLowStage CM S si sj.rankSet,M.mem y B.data.base.Y := by
  obtain ⟨i,iw,j,jw,ij,δ,V,ε,D,Q,ie,je,vr,dr,carrier,Q0,qW,D0,dW,qe,de,K,kr,W,wd,τ,τw,supp,val⟩ := born
  obtain ⟨si⟩ := S.stages i iw
  obtain ⟨sj⟩ := S.stages j jw
  obtain ⟨k,ks,kw⟩ := hw.1.2 j jw
  obtain ⟨sk⟩ := S.stages k kw
  have ide := fn.1.2 i δ si.delta ie si.edge
  have jde := fn.1.2 j ε sj.delta je sj.edge
  have vEq := ZF.v_unique_l I Z vr (ide.symm ▸ si.rank)
  have dEq := ZF.v_unique_l I Z dr (jde.symm ▸ sj.rank)
  have qEq : Q=si.conditions := Z.1.eq_of_same_members _ _ fun p=> (carrier p).trans
    ((vEq.symm ▸ si.carrier) p).symm
  have ijδ := zhu_stage_mono CM hw fn woodin inc i j si.delta sj.delta ij si.edge sj.edge
  obtain ⟨B⟩ := zhu_actual_low_stage CM S hw kw si sj sk ijδ (inc j k sj.delta sk.delta ks sj.edge sk.edge)
    (woodin j sj.delta sj.edge) (woodin k sk.delta sk.edge)
  have qe' : Q0=B.Q := S.F0iso.function.2.2 si.conditions si.condIn Q0 qW B.Q
    (S.F0iso.function.bound_l B.qEdge).2 (qEq ▸ qe) B.qEdge
  have de' : D0=B.D := S.F0iso.function.2.2 sj.rankSet sj.rankIn D0 dW B.D
    (S.F0iso.function.bound_l B.rankEdge).2 (dEq ▸ de) B.rankEdge
  have kEq : K=B.K := by
    apply Z.1.eq_of_same_members
    intro p
    constructor
    · intro hp
      obtain ⟨a,ax,aq,hit,ae⟩ := (kr.2 p (kr.1 p hp)).mp hp
      exact (B.hits p).mpr ⟨a,⟨qEq ▸ aq,ax,hit⟩,ae⟩
    · intro hp
      obtain ⟨a,h,ae⟩ := (B.hits p).mp hp
      exact (kr.2 p (S.F0iso.function.bound_l ae).2).mpr ⟨a,h.2.1,qEq.symm ▸ h.1,h.2.2,ae⟩
  exact ⟨i,j,si,sj,iw,jw,ij,B,B.data.value_mem CM (de' ▸ wd) (qe' ▸ supp) (kEq ▸ val)⟩

#print axioms zhu_low_stage_born
#print axioms zhu_low_born_stage
end UltimateL.RouteCol
