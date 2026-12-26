import UltimateL_WoodinGHNormGeneratedStep
import UltimateL_WoodinGHNormNativeHistory

/-! One bounded formula recognises the full *seeded* Jensen level in
any transitive carrier from its ordinal and stage graph.  It remains
sound after a bounded finite-fragment hull is collapsed, even when no
closure-recursion certificate or Mostowski map is in the old stage. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "K₁" => ZF.models_kpi_l Z
set_option maxHeartbeats 1000000

private set_predicate LevelRow / levelRow_m (w V S i G Y) in M :=
  ⟪∀ z ∈ V, z ∈ Y ↔ z ∈ S ∨ ∃ j ∈ i, ∃ A ∈ V, rd_entry0_sat_l(j,A,G) ∧ GhNormGenerated(w,V,A,z)⟫
private theorem row_delta {d} (w V S i G Y : Term d) : (levelRow_m w V S i G Y).IsDelta0 :=
  .forallMem _ (.iff (.mem ..) (.disj (.mem ..) (.existsMem _ (.existsMem _
    (.conj (rd_entry0_delta_l ..) (gh_norm_generated_delta ..))))))

set_predicate GhNormLevelTape / ghNormLevelTape_m (w S a V G) in M using K :=
  ⟪KP.ord0_sat_l(a) ∧ Formula.satisfies_isTransitive_iff(V) ∧ rd_closed_sat_l(V) ∧
    w ⊆ V ∧ S ⊆ V ∧ Fn0_d(a,V,G) ∧
    (∀ i ∈ a, ∀ Y ∈ V, rd_entry0_sat_l(i,Y,G) → LevelRow(w,V,S,i,G,Y)) ∧ LevelRow(w,V,S,a,G,V)⟫

theorem gh_norm_level_tape_delta {d} (w S a V G : Term d) : (ghNormLevelTape_m w S a V G).IsDelta0 :=
  .conj (KP.ord0_delta_l _) <| .conj (Formula.isTransitive_delta0 _) <| .conj (rd_step_delta_l ..) <|
    .conj (.atom ..) <| .conj (.atom ..) <| .conj (fn0_delta_l ..) <|
    .conj (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (row_delta ..)))) (row_delta ..)

include Z in
private theorem row_exact {w S i V G Y : M.Domain} (hw : M.IsOmega w) (tr : M.TransitiveSet V)
    (rud : Rd_closed_d V) (wv : M.MemberSubset w V) (sv : M.MemberSubset S V) (yv : M.MemberSubset Y V)
    (bound : ∀ j A, Rd_entry_d j A G → M.mem A V)
    (past : ∀ j, M.mem j i → ∀ A, Rd_entry_d j A G ↔ Relative.Ja_value_d S j A) :
    LevelRow (M:=M) w V S i G Y ↔ Relative.Ja_value_d S i Y := by
  obtain ⟨C,ci⟩ := ja_value_exists_l S K₁ i
  have read z : M.mem z C ↔ M.mem z S ∨ ∃ j, M.mem j i ∧ ∃ A, M.mem A V ∧
      Rd_entry_d j A G ∧ GhNormGenerated (M:=M) w V A z := by
    rw [ja_equation_l S K₁ ci]
    apply or_congr_right
    constructor
    · rintro ⟨j,ji,A,ja,B,nxt,zb⟩
      have edge := (past j ji A).mpr ja
      have av := bound j A edge
      exact ⟨j,ji,A,av,edge,(gh_norm_generated_exact Z hw tr rud wv av nxt).mpr zb⟩
    · rintro ⟨j,ji,A,_,edge,p⟩
      obtain ⟨B,nxt⟩ := jh_step_exists_l K₁ A
      exact ⟨j,ji,A,(past j ji A).mp edge,B,nxt,gh_norm_generated_sound Z nxt p⟩
  have cv : M.MemberSubset C V := by
    intro z zc
    rcases (read z).mp zc with zs|⟨_,_,_,_,_,_,_,_,_,_,X,_,_,_,fx,_,⟨_,_,ix⟩,_⟩
    · exact sv z zs
    · exact (fx.bound_l ix).2
  constructor
  · intro row
    have eq := Z.1.eq_of_same_members Y C fun z=>(Classical.em (M.mem z V)).elim
      (fun zv=>(row z zv).trans (read z).symm) (fun no=>iff_of_false (fun zy=>no (yv z zy)) (fun zc=>no (cv z zc)))
    exact eq.symm ▸ ci
  · intro ty
    have eq := ja_value_unique_l S K₁ ty ci
    exact fun z _=>eq.symm ▸ read z

private set_predicate TrueRow / trueRow_m (S a G i) in M :=
  ⟪i ∈ a → ∀ Y, rd_entry0_sat_l(i,Y,G) ↔ Relative.ja_value_sat_l(S,i,Y)⟫

include Z in
theorem gh_norm_level_tape_sound {w S a V G : M.Domain} (hw : M.IsOmega w)
    (tape : GhNormLevelTape (M:=M) w S a V G) : Ja_d S a V := by
  obtain ⟨oa,tr,rud,wv,sv,fn,rows,top⟩ := tape
  have bound i Y (edge : Rd_entry_d i Y G) := (fn.bound_l edge).2
  let φ : UnarySchema 3 := ⟨closedₛ trueRow_m (.bound 1) (.bound 2) (.bound 3) .newest⟩
  let ρ : Env M 3 := ⟨fun k=>[S,a,G].get k,fun _=>S⟩
  have sat i : φ.denote ρ i ↔ TrueRow (M:=M) S a G i := by
    simp only [φ,schema_eval,trueRow_sat_l Z.1];rfl
  have all i : φ.denote ρ i := by
    apply ZF.mem_ind_l M Z J φ ρ ?_ i
    intro j ih
    apply (sat j).mpr
    intro ja Y
    have past k (kj : M.mem k j) := (sat k).mp (ih k kj) (oa.transitive j ja k kj)
    have sound {B} (en : Rd_entry_d j B G) := (row_exact Z hw tr rud wv sv (tr B (bound j B en)) bound past).mp
      (rows j ja B (bound j B en) en)
    constructor
    · exact sound
    · intro actual
      obtain ⟨B,_,en⟩ := fn.2.1 j ja
      exact ja_value_unique_l S K₁ (sound en) actual ▸ en
  exact ⟨oa,(row_exact Z hw tr rud wv sv (fun _=>id) bound (fun j ja=>(sat j).mp (all j) ja)).mp top⟩

include Z in
theorem gh_norm_jensen_condensation_tape {w S a V U : M.Domain} (hw : M.IsOmega w) (ss : M.TransitiveSet S)
    (v : Ja_d S a V) (step : Jh_step_d V U) (rud : Rd_closed_d V) (wv : M.MemberSubset w V) :
    ∃ G, M.mem G U ∧ GhNormLevelTape (M:=M) w S a V G := by
  obtain ⟨G,gu,funG,history⟩ := gh_norm_jensen_native_history_graph Z ss v step
  have tr := ja_transitive_l S K₁ ss v.2
  have sv := ja_seed_l S K₁ v.2
  have bound i A (en : Rd_entry_d i A G) := funG.output_mem_of_pairMember en
  have strip i (ia : M.mem i a) Y : Rd_entry_d i Y G ↔ Relative.Ja_value_d S i Y :=
    (history i Y).trans (and_iff_right ia)
  refine ⟨G,gu,v.1,tr,rud,wv,sv,fn0_of_function_l K funG,?_,?_⟩
  · intro i ia Y yv edge
    exact (row_exact Z hw tr rud wv sv (tr Y yv) bound (fun j ji=>strip j (v.1.transitive i ia j ji))).mpr
      ((strip i ia Y).mp edge)
  · exact (row_exact Z hw tr rud wv sv (fun _=>id) bound strip).mpr v.2

#print axioms gh_norm_level_tape_sound
#print axioms gh_norm_jensen_condensation_tape
end UltimateL.Intro.RankMarker
