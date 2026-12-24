import UltimateL_WoodinGHNormBoundedStage

/-! Finite or transfinite prefix tapes are checked by one bounded
formula. Soundness is by membership induction *in the ambient model*,
not by induction on its externally possibly ill-founded ordinals. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "K₁" => ZF.models_kpi_l Z
set_option maxHeartbeats 2700000

set_predicate GhNormStageTrace / ghNormStageTrace_m (V S i q) in M :=
  ⟪Fn0_d(i,V,q) ∧ ∀ j ∈ i, ∀ A ∈ V, rd_entry0_sat_l(j,A,q) → GhNormStageRow(V,S,j,q,A)⟫

theorem gh_norm_stage_trace_delta {n} (V S i q : Term n) : (ghNormStageTrace_m V S i q).IsDelta0 :=
  .conj (fn0_delta_l ..) (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (gh_norm_stage_row_delta ..))))

set_predicate GhNormStageHistory / ghNormStageHistory_m (S i T q) in M :=
  ⟪Fn0_d(i,T,q) ∧ ∀ j ∈ i, ∀ A, rd_entry0_sat_l(j,A,q) ↔ Relative.ja_value_sat_l(S,j,A)⟫

private set_predicate RowCorrect / rowCorrect_m (S V i q j) in M :=
  ⟪j ∈ i → ∀ A ∈ V, rd_entry0_sat_l(j,A,q) ↔ Relative.ja_value_sat_l(S,j,A)⟫

include Z in
theorem gh_norm_trace_correct {S a V i q : M.Domain} (tr : M.TransitiveSet V)
    (level : Ja_d S a V) (ia : M.mem i a) (tape : GhNormStageTrace (M:=M) V S i q) :
    ∀ j, M.mem j i → ∀ T, M.mem T V → (Rd_entry_d j T q ↔ Relative.Ja_value_d S j T) := by
  let φ : UnarySchema 4 := ⟨closedₛ rowCorrect_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest⟩
  let ρ : Env M 4 := ⟨fun n=>[S,V,i,q].get n,fun _=>i⟩
  have sat j : φ.denote ρ j ↔ RowCorrect (M:=M) S V i q j := by
    simp only [φ,schema_eval,rowCorrect_sat_l Z.1];rfl
  intro j
  apply (sat j).mp
  apply ZF.mem_ind_l M Z J φ ρ ?_ j
  intro n ih
  apply (sat n).mpr
  intro ni T tv
  have past m (mn : M.mem m n) := (sat m).mp (ih m mn) ((level.1.mem ia).transitive n ni m mn)
  have nh := level.1.transitive i ia n ni
  constructor
  · intro en
    exact (gh_norm_bounded_stage_row Z tr level nh tv past).mp (tape.2 n ni T tv en)
  · intro jt
    obtain ⟨A,av,edge⟩ := tape.1.2.1 n ni
    have same := ja_value_unique_l S K₁ ((gh_norm_bounded_stage_row Z tr level nh av past).mp (tape.2 n ni A av edge)) jt
    exact same ▸ edge

include Z in
theorem gh_norm_history_trace {S a V i T q : M.Domain} (tr : M.TransitiveSet V)
    (level : Ja_d S a V) (ia : M.mem i a) (jt : Relative.Ja_value_d S i T)
    (history : GhNormStageHistory (M:=M) S i T q) : GhNormStageTrace (M:=M) V S i q := by
  have tv := ja_mem_l S K₁ ia jt level.2
  have f := (fn0_function_l K history.1).mono_target_l J (tr T tv)
  refine ⟨fn0_of_function_l K f,?_⟩
  intro j ji A av en
  have eqn := (history.2 j ji A).mp en
  exact (gh_norm_bounded_stage_row Z tr level (level.1.transitive i ia j ji) av fun n nj B _=>
    history.2 n ((level.1.mem ia).transitive j ji n nj) B).mpr eqn

set_predicate GhNormStageLabel / ghNormStageLabel_m (V S i T) in M :=
  ⟪∃ q ∈ V, GhNormStageTrace(V,S,i,q) ∧ GhNormStageRow(V,S,i,q,T)⟫

theorem gh_norm_stage_label_delta {n} (V S i T : Term n) : (ghNormStageLabel_m V S i T).IsDelta0 :=
  .existsMem _ (.conj (gh_norm_stage_trace_delta ..) (gh_norm_stage_row_delta ..))

include Z in
theorem gh_norm_stage_label_exact {S a V i T G : M.Domain} (tr : M.TransitiveSet V) (level : Ja_d S a V)
    (ia : M.mem i a) (jt : Relative.Ja_value_d S i T) (gv : M.mem G V)
    (hist : GhNormStageHistory (M:=M) S i T G) (A : M.Domain) (av : M.mem A V) :
    GhNormStageLabel (M:=M) V S i A ↔ Relative.Ja_value_d S i A := by
  constructor
  · rintro ⟨q,_,trace,row⟩
    exact (gh_norm_bounded_stage_row Z tr level ia av (gh_norm_trace_correct Z tr level ia trace)).mp row
  · intro ja
    exact ⟨G,gv,gh_norm_history_trace Z tr level ia jt hist,
      (gh_norm_bounded_stage_row Z tr level ia av fun j ji B _=>hist.2 j ji B).mpr ja⟩

#print axioms gh_norm_trace_correct
#print axioms gh_norm_stage_label_exact
end UltimateL.Intro.RankMarker
