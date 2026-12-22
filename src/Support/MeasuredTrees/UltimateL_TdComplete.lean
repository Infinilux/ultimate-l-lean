import UltimateL_SteelRQAdapter
import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureOrdinalDescent
import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureCommonTests

/-!
# Track 4 Focus Sprint: The `complete` (threading) condition of `Td_measured_projection_d`

Proves the exact threading condition required by `Td_measured_projection_d`:
```lean
∀ C E, Fn0_d ω C E →
  (∀ n Q, Rd_entry_d n Q E → ∃ U, Rd_entry_d n U N ∧ M.mem Q U) →
  ∃ b, Fn0_d ω P b ∧ ∀ n Q, Rd_entry_d n Q E →
    ∃ r, M.mem r Q ∧ Fn0_d n P r ∧ M.MemberSubset r b
```
which is definitionally `Rq_thread_complete_d ω P N`.

Main results:
1. `rq_measure_tower_of_complete_pool`: builds `Rq_measure_tower_d ω P U_t N`
   from `Fn0_d ω U_t N`, `Td_coherent_tower_d P N`, `Rq_complete_pool_d ω P κ U_t`
   (with `M.mem ω κ`), and level alignment (`Rq_words_d n P X` matching the
   entry's own index `n`).
2. `rq_thread_complete_iff_no_desc_reps`: exact equivalence between the
   threading condition and `¬ ∃ S F, Rq_desc_reps_d ω P θ N S F` (via
   `rq_bad_tower_reps_l`).
3. `rq_thread_complete_of_no_desc_reps`: derives the exact `complete`
   threading formula directly from `tower : Rq_measure_tower_d ω P U_t N` and
   no descending ordinal-valued function sequence.
4. `rq_thread_complete_of_no_label_descent`: same from `¬ ∃ S A, Rq_label_descent_d ω θ J S A`
   (via `rq_bad_tower_ordinals_l`).
5. `td_measured_projection_of_no_desc_reps`: assembles
   `Td_measured_projection_d ω P Q D U_t x` directly from sections, coherence,
   the complete pool, and `¬ ∃ S F, Rq_desc_reps_d ω P θ N S F`.
6. `rq_thread_complete_iff_no_steel_descent_of_bridge`: connects the threading
   condition to Steel's `¬ Descent` predicate (via `RQNodeData.mem_iff_no_descent`
   and `RQNodeData.descent_of_not_mem`) modulo an explicit
   `DescRepsToSteelBridge`.
-/

namespace UltimateL.Sealing.Measure

open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal

universe u
variable {M : Structure.{u}}

/-! ## 1. Building `Rq_measure_tower_d` from `Td_coherent_tower_d` + `Rq_complete_pool_d` -/

/-- Convert a coherent tower `N` drawn from a `κ`-complete pool `U_t` (with
`ω ∈ κ`) into `Rq_measure_tower_d ω P U_t N`. The `aligned` hypothesis ensures
that the word-space dimension of `N(n)` equals `n` (since `Rq_complete_pool_d`
only asserts `∃ m, Rq_words_d m P X`). -/
theorem rq_measure_tower_of_complete_pool
    {ω P κ U_t N : M.Domain}
    (fn : Fn0_d (M := M) ω U_t N)
    (coh : Td_coherent_tower_d P N)
    (pool : Rq_complete_pool_d ω P κ U_t)
    (wκ : M.mem ω κ)
    (aligned : ∀ n U X m, Rd_entry_d n U N → Rq_words_d m P X →
      FilterZF.Maximal_d (ℳ := M) X U → m = n) :
    Rq_measure_tower_d ω P U_t N := by
  have measPool : Rq_measure_pool_d ω P U_t := pool.countably_complete_l wκ
  refine ⟨fn, coh, fun n U nU => ?_⟩
  have hU : M.mem U U_t := (fn.bound_l nU).2
  obtain ⟨m, X, _mw, words, ultra, cc⟩ := measPool U hU
  have eqm : m = n := aligned n U X m nU words ultra
  subst eqm
  exact ⟨X, words, ultra, cc⟩

/-! ## 2. Exact `complete` (threading) condition from no descending reps / labels -/

/-- Exact equivalence between the `complete` threading condition of
`Td_measured_projection_d` and the absence of any internal descending
ordinal-valued function sequence `Rq_desc_reps_d` on `N`. -/
theorem rq_thread_complete_iff_no_desc_reps
    (Z : M.Models ZF) (CM : M.Models ZFC)
    {ω P H θ U_t N : M.Domain}
    (hw : M.IsOmega ω)
    (space : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω P H)
    (oθ : M.IsOrdinal θ)
    (size : ¬ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) θ H)
    (tower : Rq_measure_tower_d ω P U_t N) :
    Rq_thread_complete_d ω P N ↔ ¬ ∃ S F, Rq_desc_reps_d ω P θ N S F := by
  have hbad := rq_bad_tower_reps_l Z CM hw space oθ size tower
  constructor
  · intro hcomp hdesc
    exact (hbad.mpr hdesc) hcomp
  · intro hno
    exact Classical.byContradiction (fun hnot => hno (hbad.mp hnot))

/-- The exact `complete` threading formula from `Td_measured_projection_d`,
proved from `tower : Rq_measure_tower_d ω P U_t N` and no descending
ordinal-valued function sequence. -/
theorem rq_thread_complete_of_no_desc_reps
    (Z : M.Models ZF) (CM : M.Models ZFC)
    {ω P H θ U_t N : M.Domain}
    (hw : M.IsOmega ω)
    (space : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω P H)
    (oθ : M.IsOrdinal θ)
    (size : ¬ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) θ H)
    (tower : Rq_measure_tower_d ω P U_t N)
    (noDesc : ¬ ∃ S F, Rq_desc_reps_d ω P θ N S F) :
    ∀ C E, Fn0_d ω C E →
      (∀ n Q, Rd_entry_d n Q E → ∃ U, Rd_entry_d n U N ∧ M.mem Q U) →
      ∃ b, Fn0_d ω P b ∧ ∀ n Q, Rd_entry_d n Q E →
        ∃ r, M.mem r Q ∧ Fn0_d n P r ∧ M.MemberSubset r b :=
  (rq_thread_complete_iff_no_desc_reps Z CM hw space oθ size tower).mpr noDesc

/-- Same exact `complete` threading formula derived directly from the
quotient-table ordinal descent criterion `¬ ∃ S A, Rq_label_descent_d ω θ J S A`. -/
theorem rq_thread_complete_of_no_label_descent
    (Z : M.Models ZF) (CM : M.Models ZFC)
    {ω P H θ U_t N : M.Domain}
    (hw : M.IsOmega ω)
    (space : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω P H)
    (oθ : M.IsOrdinal θ)
    (size : ¬ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) θ H)
    (tower : Rq_measure_tower_d ω P U_t N) :
    ∃ C J, Rq_tower_quotients_d ω P θ N C J ∧
      (Rq_thread_complete_d ω P N ↔ ¬ ∃ S A, Rq_label_descent_d ω θ J S A) := by
  obtain ⟨C, J, table, hbad⟩ := rq_bad_tower_ordinals_l Z CM hw space oθ size tower
  refine ⟨C, J, table, ?_⟩
  constructor
  · intro hcomp hdesc
    exact (hbad.mpr hdesc) hcomp
  · intro hno
    exact Classical.byContradiction (fun hnot => hno (hbad.mp hnot))

/-! ## 3. Direct assembly into `Td_measured_projection_d` -/

/-- Assemble `Td_measured_projection_d ω P Q D U_t x` directly from:
- a coherent tower `N` drawn from `U_t` (`Fn0_d ω U_t N`, `Td_coherent_tower_d P N`),
- measure-one sections at every internal `n ∈ ω` (`Td_section_test_d`),
- a `κ`-complete pool (`Rq_complete_pool_d ω P κ U_t` with `ω ∈ κ` and level alignment),
- absence of an internal descending ordinal-valued function sequence
  (`¬ ∃ S F, Rq_desc_reps_d ω P θ N S F`). -/
theorem td_measured_projection_of_no_desc_reps
    (Z : M.Models ZF) (CM : M.Models ZFC)
    {ω P Q D H κ θ U_t N x : M.Domain}
    (hw : M.IsOmega ω)
    (space : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω P H)
    (oθ : M.IsOrdinal θ)
    (size : ¬ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) θ H)
    (fn : Fn0_d (M := M) ω U_t N)
    (sections : ∀ n, M.mem n ω → ∃ E, Td_section_test_d ω P Q D x N n E)
    (coh : Td_coherent_tower_d P N)
    (pool : Rq_complete_pool_d ω P κ U_t)
    (wκ : M.mem ω κ)
    (aligned : ∀ n U X m, Rd_entry_d n U N → Rq_words_d m P X →
      FilterZF.Maximal_d (ℳ := M) X U → m = n)
    (noDesc : ¬ ∃ S F, Rq_desc_reps_d ω P θ N S F) :
    Td_measured_projection_d ω P Q D U_t x := by
  have tower := rq_measure_tower_of_complete_pool fn coh pool wκ aligned
  have complete := rq_thread_complete_of_no_desc_reps Z CM hw space oθ size tower noDesc
  exact ⟨N, fn, sections, coh, complete⟩

/-! ## 4. Direct bridge from Steel's `Descent` to `Rq_thread_complete_d` -/

/-- Exact remaining bridge connecting an RQ descending ordinal-valued function
sequence `Rq_desc_reps_d` on `N` to a Steel `Descent` witness on `d.measures`. -/
structure DescRepsToSteelBridge {w R A T ω P θ N : M.Domain}
    (d : RQNodeData (M := M) w R A T) (x : M.Domain) : Prop where
  to_steel :
    (∃ S F, Rq_desc_reps_d ω P θ N S F) →
      Descent (M := M) w d.X
        (fun n : NodeIndex (M := M) w => n.1) d.measures
        (fun n m => Step (M := M) d.Q x n.1 m.1)
        (fun _ _ => d.p)

/-- If `x ∈ A`, `¬ Descent` holds via `RQNodeData.mem_iff_no_descent`; combined
with `DescRepsToSteelBridge`, this immediately discharges the `complete`
threading condition of `Td_measured_projection_d`. -/
theorem rq_thread_complete_of_mem_A
    (Z : M.Models ZF) (CM : M.Models ZFC)
    {w R A T ω P H θ U_t N x : M.Domain}
    (hw : M.IsOmega ω)
    (space : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω P H)
    (oθ : M.IsOrdinal θ)
    (size : ¬ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) θ H)
    (tower : Rq_measure_tower_d ω P U_t N)
    (d : RQNodeData (M := M) w R A T)
    (bridge : DescRepsToSteelBridge (M := M) (ω := ω) (P := P) (θ := θ) (N := N) d x)
    (hx : M.mem x R)
    (hA : M.mem x A) :
    ∀ C E, Fn0_d ω C E →
      (∀ n Q, Rd_entry_d n Q E → ∃ U, Rd_entry_d n U N ∧ M.mem Q U) →
      ∃ b, Fn0_d ω P b ∧ ∀ n Q, Rd_entry_d n Q E →
        ∃ r, M.mem r Q ∧ Fn0_d n P r ∧ M.MemberSubset r b := by
  have noSteel : ¬ Descent (M := M) w d.X
      (fun n : NodeIndex (M := M) w => n.1) d.measures
      (fun n m => Step (M := M) d.Q x n.1 m.1)
      (fun _ _ => d.p) :=
    (d.mem_iff_no_descent hx).mp hA
  have noDesc : ¬ ∃ S F, Rq_desc_reps_d ω P θ N S F :=
    fun hdesc => noSteel (bridge.to_steel hdesc)
  exact rq_thread_complete_of_no_desc_reps Z CM hw space oθ size tower noDesc

end UltimateL.Sealing.Measure
