import UltimateL_WoodinGHNormSuccessorSeparation
import YesMetaZFC.SetTheory.CumulativeFunction

/-! Bounded recognition of a true Jensen next step, using only the
candidate sets of a surrounding actual segment. When the true next
step is in the segment it is a competitor, so this restricted
minimality statement has no spurious solutions. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "K₁" => ZF.models_kpi_l Z
set_option maxHeartbeats 2000000

set_predicate GhNormStepIn / ghNormStepIn_m (V A B) in M using K :=
  ⟪A ⊆ B ∧ A ∈ B ∧ rd_closed_sat_l(B) ∧ ∀ C ∈ V, A ⊆ C → A ∈ C → rd_closed_sat_l(C) → B ⊆ C⟫

theorem gh_norm_step_in_delta {n} (V A B : Term n) : (ghNormStepIn_m V A B).IsDelta0 :=
  .conj (.atom ..) (.conj (.mem ..) (.conj (rd_step_delta_l ..) (.forallMem _
    (.imp (.atom ..) (.imp (.mem ..) (.imp (rd_step_delta_l ..) (.atom ..)))))))

include Z in
private theorem minimum {A B C : M.Domain} (actual : Jh_step_d A B) (sub : M.MemberSubset A C)
    (ac : M.mem A C) (closed : Rd_closed_d C) : M.MemberSubset B C := by
  obtain ⟨D,ad,cl⟩ := actual
  apply (rd_closure_spec_l K₁ cl).2.2 C closed
  intro y dy
  rcases (ad y).mp dy with ya|same
  · exact sub y ya
  · exact (Z.1.eq_of_same_members y A same).symm ▸ ac

include Z in
theorem gh_norm_step_in_true {V A B : M.Domain} (actual : Jh_step_d A B) : GhNormStepIn (M:=M) V A B := by
  obtain ⟨closed,sub,mem⟩ := jh_step_spec_l K₁ actual
  exact ⟨sub,mem,closed,fun C _ infl inc cl=>minimum Z actual infl inc cl⟩

include Z in
theorem gh_norm_step_in_eq {V A B C : M.Domain} (actual : Jh_step_d A B) (bv : M.mem B V)
    (localStep : GhNormStepIn (M:=M) V A C) : C=B := by
  obtain ⟨closed,sub,mem⟩ := jh_step_spec_l K₁ actual
  have l := localStep.2.2.2 B bv sub mem closed
  have r := minimum Z actual localStep.1 localStep.2.1 localStep.2.2.1
  exact Z.1.eq_of_same_members _ _ fun x=>⟨l x,r x⟩

set_predicate GhNormStageRow / ghNormStageRow_m (V S i q T) in M :=
  ⟪∀ z ∈ V, z ∈ T ↔ z ∈ S ∨ ∃ j ∈ i, ∃ A ∈ V, ∃ B ∈ V,
      rd_entry0_sat_l(j,A,q) ∧ GhNormStepIn(V,A,B) ∧ z ∈ B⟫

theorem gh_norm_stage_row_delta {n} (V S i q T : Term n) : (ghNormStageRow_m V S i q T).IsDelta0 :=
  .forallMem _ (.iff (.mem ..) (.disj (.mem ..) (.existsMem _ (.existsMem _ (.existsMem _
    (.conj (rd_entry0_delta_l ..) (.conj (gh_norm_step_in_delta ..) (.mem ..))))))))

include Z in
private theorem future_in {S a V i j A B : M.Domain} (level : Ja_d S a V) (ia : M.mem i a) (ji : M.mem j i)
    (ja : Relative.Ja_value_d S j A) (step : Jh_step_d A B) : M.mem B V := by
  have oi := level.1.mem ia
  have oj := oi.mem ji
  obtain ⟨k,sk⟩ := KP.exists_successor K j
  have ok := KP.successor_isOrdinal K oj sk
  obtain ⟨T,jt⟩ := ja_value_exists_l S K₁ k
  have eq := jh_step_unique_l K₁ (ja_successor_l S K₁ oj sk ja jt) step
  have ki : M.MemberSubset k i := fun p pk=>((sk p).mp pk).elim (fun pj=>oi.transitive j ji p pj)
    (fun same=>(Z.1.eq_of_same_members p j same).symm ▸ ji)
  exact eq ▸ ja_mem_l S K₁ (ordinal_down_l K ok level.1 ki ia) jt level.2

include Z in
theorem gh_norm_bounded_stage_row {S a V i q T : M.Domain} (tr : M.TransitiveSet V)
    (level : Ja_d S a V) (ia : M.mem i a) (tv : M.mem T V)
    (past : ∀ j, M.mem j i → ∀ A, M.mem A V → (Rd_entry_d j A q ↔ Relative.Ja_value_d S j A)) :
    GhNormStageRow (M:=M) V S i q T ↔ Relative.Ja_value_d S i T := by
  obtain ⟨T',jt⟩ := ja_value_exists_l S K₁ i
  have t'v := ja_mem_l S K₁ ia jt level.2
  have row : GhNormStageRow (M:=M) V S i q T' := by
    intro z _
    apply (ja_equation_l S K₁ jt z).trans
    apply or_congr_right
    constructor
    · rintro ⟨j,ji,A,ja,B,step,zb⟩
      have av := ja_mem_l S K₁ (level.1.transitive i ia j ji) ja level.2
      exact ⟨j,ji,A,av,B,future_in Z level ia ji ja step,(past j ji A av).mpr ja,gh_norm_step_in_true Z step,zb⟩
    · rintro ⟨j,ji,A,av,B,_,en,loc,zb⟩
      have ja := (past j ji A av).mp en
      obtain ⟨C,step⟩ := jh_step_exists_l K₁ A
      obtain rfl := gh_norm_step_in_eq Z step (future_in Z level ia ji ja step) loc
      exact ⟨j,ji,A,ja,B,step,zb⟩
  constructor
  · intro got
    have eq : T=T' := Z.1.eq_of_same_members T T' fun z => (Classical.em (M.mem z V)).elim
      (fun zv=>(got z zv).trans (row z zv).symm)
      (fun no=>iff_of_false (fun h=>no (tr T tv z h)) (fun h=>no (tr T' t'v z h)))
    exact eq ▸ jt
  · intro actual
    exact ja_value_unique_l S K₁ jt actual ▸ row

#print axioms gh_norm_step_in_eq
#print axioms gh_norm_bounded_stage_row
end UltimateL.Intro.RankMarker
