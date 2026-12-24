import UltimateL_WoodinGHNormStageTrace
import UltimateL_WoodinGHClubWords
import YesMetaZFC.SetTheory.InnerModel.Relative.OrdinalSupport

/-! Every true finite or transfinite history i ↦ J_i(S), i<α, is an
*element* of J_{α+1}(S), for transitive S. The bounded tests use only
J_α: every earlier prefix occurs there by internal ordinal induction.
No countability, choice, external chart, or elementarity assumption. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "K₁" => ZF.models_kpi_l Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 1000000

private set_predicate HistoryAvailable / historyAvailable_m (S i) in M using K :=
  ⟪KP.ord0_sat_l(i) → ∀ a V U, KP.succ0_sat_l(a,i) → Relative.ja_value_sat_l(S,i,V) →
    Relative.ja_value_sat_l(S,a,U) → ∃ G ∈ U, GhNormStageHistory(S,i,V,G)⟫

private set_predicate HistoryPair / historyPair_m (V S a p) in M :=
  ⟪∃ i ∈ a, ∃ T ∈ V, kpair0_sat_l(p,i,T) ∧ GhNormStageLabel(V,S,i,T)⟫

private theorem pair_delta {n} (V S a p : Term n) : (historyPair_m V S a p).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (gh_norm_stage_label_delta ..)))

include Z in
private theorem history_step {S a : M.Domain} (ss : M.TransitiveSet S)
    (past : ∀ i, M.mem i a → HistoryAvailable (M:=M) S i) : HistoryAvailable (M:=M) S a := by
  intro oa b V U succ v u
  have st := ja_successor_l S K₁ oa succ v u
  have tv := ja_transitive_l S K₁ ss v
  have rud := (jh_step_spec_l K₁ st).1
  have vu := (jh_step_spec_l K₁ st).2.2
  have ob := KP.successor_isOrdinal K oa succ
  have au := ja_ordinal_subset_l K₁ ss ob u a succ.predecessor_mem
  obtain ⟨e,zero⟩ := KP.exists_empty K
  obtain ⟨S',sz⟩ := ja_value_exists_l S K₁ e
  have zeq := ja_zero_l S K₁ zero sz
  rw [zeq] at sz
  have su := ja_mem_l S K₁ (ob.empty_mem_of_nonempty K ⟨a,succ.predecessor_mem⟩ zero) sz u
  have valid i (ia : M.mem i a) T (tV : M.mem T V) :
      GhNormStageLabel (M:=M) V S i T ↔ Relative.Ja_value_d S i T := by
    obtain ⟨i',si⟩ := KP.exists_successor K i
    obtain ⟨A,ai⟩ := ja_value_exists_l S K₁ i
    obtain ⟨B,bi⟩ := ja_value_exists_l S K₁ i'
    have nxt := ja_successor_l S K₁ (oa.mem ia) si ai bi
    obtain ⟨G,gb,hist⟩ := past i ia (oa.mem ia) i' A B si ai bi
    have gv := (ja_equation_l S K₁ v G).mpr (.inr ⟨i,ia,A,ai,B,nxt,gb⟩)
    exact gh_norm_stage_label_exact Z tv ⟨oa,v⟩ ia ai gv hist T tV
  obtain ⟨X,xu,prod⟩ := gh_club_product Z rud au vu
  let φ : Delta0UnarySchema 3 := {
    code := closedₛ historyPair_m (.bound 1) (.bound 2) (.bound 3) .newest
    delta0 := deltaₛ pair_delta .. }
  let ρ : Env M 3 := ⟨fun i=>[V,S,a].get i,fun _=>S⟩
  obtain ⟨G,gu,cut⟩ := gh_norm_successor_separation Z tv st xu φ ρ
    (Fin.cases vu (Fin.cases su (Fin.cases au (fun i=>i.elim0))))
  have filter p : M.mem p G ↔ M.mem p X ∧ HistoryPair (M:=M) V S a p := by
    rw [cut];simp only [φ,schema_read,historyPair_sat_l Z.1 Z];rfl
  have edge i (ia : M.mem i a) T : Rd_entry_d i T G ↔ Relative.Ja_value_d S i T := by
    constructor
    · rintro ⟨p,pc,pg⟩
      obtain ⟨_,j,_,A,av,pc',yes⟩ := (filter p).mp pg
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M pc pc'
      exact (valid i ia T av).mp yes
    · intro jt
      have tV := ja_mem_l S K₁ ia jt v
      obtain ⟨p,pc⟩ := J.total i T
      exact ⟨p,pc,(filter p).mpr ⟨(prod p).mpr ⟨i,ia,T,tV,pc⟩,i,ia,T,tV,pc,(valid i ia T tV).mpr jt⟩⟩
  refine ⟨G,gu,⟨?_,?_,?_⟩,edge⟩
  · intro p pg
    obtain ⟨i,ia,T,tv',pc⟩ := (prod p).mp ((filter p).mp pg).1
    exact ⟨i,ia,T,tv',pc⟩
  · intro i ia
    obtain ⟨T,jt⟩ := ja_value_exists_l S K₁ i
    exact ⟨T,ja_mem_l S K₁ ia jt v,(edge i ia T).mpr jt⟩
  · intro i ia A _ B _ en en'
    exact ja_value_unique_l S K₁ ((edge i ia A).mp en) ((edge i ia B).mp en')

include Z in
theorem gh_norm_jensen_native_history {S a V U : M.Domain} (ss : M.TransitiveSet S) (level : Ja_d S a V)
    (step : Jh_step_d V U) :
    ∃ G, M.mem G U ∧ GhNormStageHistory (M:=M) S a V G := by
  let φ : UnarySchema 1 := ⟨closedₛ historyAvailable_m (.bound 1) .newest⟩
  let ρ : Env M 1 := ⟨fun _=>S,fun _=>S⟩
  have sat i : φ.denote ρ i ↔ HistoryAvailable (M:=M) S i := by
    simp only [φ,schema_eval,historyAvailable_sat_l Z Z.1];rfl
  have all i : φ.denote ρ i := ZF.mem_ind_l M Z J φ ρ
    (fun j ih=>(sat j).mpr (history_step Z ss (fun k kj=>(sat k).mp (ih k kj)))) i
  obtain ⟨b,succ⟩ := KP.exists_successor K a
  obtain ⟨U',u⟩ := ja_value_exists_l S K₁ b
  have eq := jh_step_unique_l K₁ (ja_successor_l S K₁ level.1 succ level.2 u) step
  exact eq ▸ (sat a).mp (all a) level.1 b V U' succ level.2 u

include Z in
theorem gh_norm_jensen_native_history_graph {S a V U : M.Domain} (ss : M.TransitiveSet S) (level : Ja_d S a V)
    (step : Jh_step_d V U) :
    ∃ G, M.mem G U ∧ M.IsSetFunctionFromTo J G a V ∧
      ∀ i y, Rd_entry_d i y G ↔ M.mem i a ∧ Relative.Ja_value_d S i y := by
  obtain ⟨G,gu,fn,yes⟩ := gh_norm_jensen_native_history Z ss level step
  exact ⟨G,gu,fn0_function_l K fn,fun i y => ⟨fun e=>⟨(fn.bound_l e).1,(yes i (fn.bound_l e).1 y).mp e⟩,
    fun ⟨ia,vy⟩=>(yes i ia y).mpr vy⟩⟩

#print axioms gh_norm_jensen_native_history
#print axioms gh_norm_jensen_native_history_graph
end UltimateL.Intro.RankMarker
