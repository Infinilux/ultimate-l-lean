import UltimateL_PrelimBridge
import UltimateL_PrelimZFC
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.WoodinTypeStep

/-! # From the sentence of supercompactness to both stationary towers
The proof of measurability chooses an ordinal omitted by each small subset
of δ and pushes forward the fine ultrafilter. The choice function and the
pushforward are sets of the ambient YesMetaZFC model. -/

namespace UltimateL.Prelim
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.LargeCardinal
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}} (z : M.Models ZFC) {δ : M.Domain}
local notation "Z" => ZFC.models_zf_l z
local notation "J" => kp_pair_l (ZF.modelsKP Z)

/-- Supercompactness implies measurability, without assuming an embedding
or postulating the existence of its critical point. -/
theorem measurable (sc : Intro.SupercompactAt J δ) : Measurable_d J δ := by
  obtain ⟨ω, hw, card, above⟩ := sc.1
  obtain ⟨S, U, h⟩ := supercompact_measure_exists z sc δ
  let φ : BinarySchema 0 := {code := closedₛ (.neg (.mem .newest (.bound 1)))}
  let e : Env M 0 := ⟨Fin.elim0, fun _ => δ⟩
  have read (x i : M.Domain) : φ.denote e x i ↔ ¬ M.mem i x := by
    simp only [φ, schema_eval, Formula.satisfies_neg_iff, Formula.satisfies_mem_iff]
    rfl
  have witness (x : M.Domain) (hx : M.mem x S) : ∃ i, M.mem i δ ∧ φ.denote e x i := by
    obtain ⟨_, size⟩ := (h.space x).mp hx
    apply Classical.byContradiction
    intro no
    have sub : Sub M δ x := fun i hi => Classical.byContradiction fun ni =>
      no ⟨i, hi, (read x i).mpr ni⟩
    exact size.2 (ZF.equinumerous_of_cardinalLessOrEqual Z J size.1
      (ZF.exists_inclusionInjection Z J sub))
  obtain ⟨f, fn, avoids⟩ := ZFC.uniformize_formula_l J z φ e witness
  have func := fn0_of_function_l (ZF.modelsKP Z) fn
  obtain ⟨V, push, ultra⟩ := ed_push_measure_l Z h.ultra func
  have comp := ed_push_complete_l Z h.ultra.1 func push (to_measure Z card h).2.2.2.1
  refine ⟨card, ω, V, hw, above, ultra, ?_, comp⟩
  intro i t singleton ht
  have hi := ultra.1.1 t ht i ((singleton i).mpr rfl)
  obtain ⟨T, hT, cone⟩ := h.fine i hi
  obtain ⟨B, hB, pull⟩ := ((push t).mp ht).2
  obtain ⟨x, xt, xb⟩ := h.common hT hB
  obtain ⟨j, hj, edge⟩ := ((pull x).mp xb).2
  have ji := (singleton j).mp hj
  subst j
  exact (read x i).mp (avoids x i edge) ((cone x).mp xt).2

theorem inaccessible (sc : Intro.SupercompactAt J δ) :
    M.IsRegularCardinal J δ ∧ M.IsStrongLimitCardinal J δ ∧ M.IsLimitOrdinal δ := by
  obtain ⟨ω, hw, card, above⟩ := sc.1
  have hm := measurable z sc
  exact ⟨hm.regular_l J Z, hm.strong_limit_l J z,
    ZF.infiniteCardinal_isLimitOrdinal Z J hw (ZF.omega_cardinal_l J Z hw)
      ⟨card, ZF.exists_inclusionInjection Z J (card.1.transitive ω above)⟩⟩

/-- Both towers exist at the same height and on the same V_δ. -/
theorem supercompact_towers (sc : Intro.SupercompactAt J δ) :
    ∃ ω V, M.IsOmega ω ∧ M.mem ω δ ∧ V_d J δ V ∧
      ∀ k, ∃ P R, Tower J k ω δ V P R := by
  obtain ⟨ω, hw, card, above⟩ := sc.1
  obtain ⟨V, rank⟩ := ZF.v_exists_l J Z card.1
  exact ⟨ω, V, hw, above, rank,
    fun k => tower_exists z k hw (inaccessible z sc).2.2 rank⟩

/-- Starting from an object-language sentence, produce the stationary
towers and the measure of 2.3 on each specified ground-model set. -/
theorem of_supercompact_sentence (h : M.SatisfiesSentence Intro.supercompactSentence) :
    ∃ δ ω V, M.IsOmega ω ∧ M.mem ω δ ∧ M.IsRegularCardinal J δ ∧
      M.IsStrongLimitCardinal J δ ∧ V_d J δ V ∧
      (∀ k, ∃ P R, Tower J k ω δ V P R) ∧
      ∀ A, ∃ S U, FineNormal J δ A S U := by
  obtain ⟨κ, sc⟩ := (Intro.satisfies_supercompact z).mp h
  obtain ⟨ω, V, hw, hk, rank, towers⟩ := supercompact_towers z sc
  obtain ⟨reg, strong, _⟩ := inaccessible z sc
  exact ⟨κ, ω, V, hw, hk, reg, strong, rank, towers, supercompact_measure_exists z sc⟩

end UltimateL.Prelim
