import UltimateL_SteelOrbitPool
import UltimateL_SteelRQComplement

/-!
# Cardinality bounds, κ-budget monotonicity, and end-to-end pool packaging

Packages `pool_small_of_surjection`, `rq_bad_candidate_cardinality_setup`,
`exists_rq_kappa_budget`, and `rq_ground_complement_of_pool` into a single
cardinality layer bridging `BoundedOrbitFamily` directly into
`RQGroundComplement` without external `κ`, `W`, `τ`, `Y`, `H`, `θ` assumptions.
-/

namespace UltimateL.Sealing.Measure

open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal

universe u
variable {M : Structure.{u}}

section PoolCardinality

variable (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- Reflexivity/monotonicity of `CardinalLessOrEqual` under set inclusion. -/
theorem cardinal_le_of_subset {A B : M.Domain} (sub : M.MemberSubset A B) :
    M.CardinalLessOrEqual I A B :=
  ZF.exists_inclusionInjection Z I sub

/-- Transitivity of `CardinalLessOrEqual` via injection composition. -/
theorem cardinal_le_trans {A B C : M.Domain}
    (hAB : M.CardinalLessOrEqual I A B)
    (hBC : M.CardinalLessOrEqual I B C) :
    M.CardinalLessOrEqual I A C := by
  obtain ⟨f, hf⟩ := hAB
  obtain ⟨g, hg⟩ := hBC
  exact ZF.exists_compositionInjection Z I hf hg

/-- Any sub-pool `U_t' ⊆ U_t` of a countable pool is countable. -/
theorem pool_small_of_subset
    {U_t' U_t ω : M.Domain}
    (sub : M.MemberSubset U_t' U_t)
    (small : M.CardinalLessOrEqual I U_t ω) :
    M.CardinalLessOrEqual I U_t' ω :=
  cardinal_le_trans (Z := Z) (cardinal_le_of_subset (Z := Z) sub) small

/-- Monotonicity of a `κ`-budget under passing to any larger ordinal `κ'`. -/
theorem rq_kappa_budget_mono
    {w μ κ κ' : M.Domain}
    (oκ' : M.IsOrdinal κ')
    (hle : M.MemberSubset κ κ')
    (wκ : M.mem w κ)
    (μκ : M.mem μ κ) :
    M.mem w κ' ∧ M.mem μ κ' ∧ M.IsOrdinal κ' :=
  ⟨hle w wκ, hle μ μκ, oκ'⟩

/-- Strict ordinal step preserves `κ`-budget membership. -/
theorem rq_kappa_budget_lt
    {w μ κ κ' : M.Domain}
    (oκ' : M.IsOrdinal κ')
    (hlt : M.mem κ κ')
    (wκ : M.mem w κ)
    (μκ : M.mem μ κ) :
    M.mem w κ' ∧ M.mem μ κ' ∧ M.IsOrdinal κ' :=
  rq_kappa_budget_mono oκ' (oκ'.transitive.memberSubset hlt) wκ μκ

/-- From a `κ`-budget with `M.mem μ κ` and `M.CardinalLessOrEqual I P_w μ`,
any cardinal `τ` injecting into `𝒫(w)` (in particular, the cardinal representative
`|𝒫(w)|`) satisfies `M.mem τ κ`. -/
theorem continuum_lt_kappa_of_budget
    {w P_w μ κ : M.Domain}
    (pow_w : M.IsPowerSetOf P_w w)
    (card_μ : M.IsCardinal I μ)
    (oκ : M.IsOrdinal κ)
    (μκ : M.mem μ κ)
    (le_w : M.CardinalLessOrEqual I P_w μ) :
    ∀ W τ,
      M.IsPowerSetOf W w → M.IsCardinal I τ →
      M.CardinalLessOrEqual I τ W → M.mem τ κ := by
  intro W τ powW cardτ hτW
  have hWP : W = P_w := Z.1.eq_of_same_members W P_w fun s => (powW s).trans (pow_w s).symm
  subst W
  have kp := ZF.modelsKP Z
  rcases cardτ.1.trichotomy Z.1 card_μ.1
      (KP.difference_exists_d kp) (KP.intersection_exists_d kp τ μ) with
    heq | hlt | hgt
  · exact (Z.1.eq_of_same_members τ μ heq) ▸ μκ
  · exact oκ.transitive μ μκ τ hlt
  · have hμτ : M.CardinalLessOrEqual I μ τ :=
      cardinal_le_of_subset (Z := Z) (cardτ.1.transitive.memberSubset hgt)
    have heqμτ : M.Equinumerous I μ τ :=
      ZF.equinumerous_of_cardinalLessOrEqual Z I hμτ (cardinal_le_trans (Z := Z) hτW le_w)
    exact False.elim (cardτ.2 μ hgt heqμτ)

/-- Convenience specialization: for `P_w = 𝒫(w)` and `μ` a cardinal with
`M.CardinalLessOrEqual I P_w μ` and `M.mem μ κ`, `rq_bad_candidate_cardinality_setup`
applies directly via `ZFC.cardinal_rep_l`. -/
theorem rq_bad_candidate_cardinality_of_budget
    (CM : M.Models ZFC)
    {ω P U_t P_w μ κ : M.Domain}
    (hw : M.IsOmega ω)
    (pow_w : M.IsPowerSetOf P_w ω)
    (card_μ : M.IsCardinal I μ)
    (oκ : M.IsOrdinal κ)
    (μκ : M.mem μ κ)
    (le_w : M.CardinalLessOrEqual I P_w μ) :
    ∃ W τ Y H θ,
      M.IsPowerSetOf W ω ∧
      M.CardinalLessOrEqual I W τ ∧
      M.mem τ κ ∧
      M.IsCartesianProduct I Y U_t P ∧
      Fseq_space_d I ω Y H ∧
      M.IsOrdinal θ ∧
      (∃ z, M.mem z θ) ∧
      ¬ M.CardinalLessOrEqual I θ H := by
  obtain ⟨τ, cardτ, fτ, bijτ⟩ := ZFC.cardinal_rep_l I CM P_w
  obtain ⟨gτ, revτ⟩ := ZF.exists_inverseBijection Z I bijτ
  have size : M.CardinalLessOrEqual I P_w τ := ⟨gτ, revτ.1⟩
  have τκ : M.mem τ κ :=
    continuum_lt_kappa_of_budget (Z := Z) pow_w card_μ oκ μκ le_w P_w τ pow_w cardτ ⟨fτ, bijτ.1⟩
  obtain ⟨Y, pair⟩ := ZF.exists_cartesianProduct Z I U_t P
  obtain ⟨H, space⟩ := ZF.fseq_space_exists_l I Z hw Y
  obtain ⟨θ, hart⟩ := ZF.exists_hartogsNumber Z I H
  have bound : ¬ M.CardinalLessOrEqual I θ H :=
    hart.not_cardinalLessOrEqual (ZF.modelsKP Z)
  have ne : ∃ z, M.mem z θ := by
    apply Classical.byContradiction
    intro emp
    exact bound (ZF.exists_inclusionInjection Z I (fun i hi => (emp ⟨i, hi⟩).elim))
  exact ⟨P_w, τ, Y, H, θ, pow_w, size, τκ, pair, space, hart.1, ne, bound⟩

end PoolCardinality

/-- Full cardinality package combining `exists_rq_kappa_budget`,
`pool_small_of_surjection`, and `rq_bad_candidate_cardinality_setup` so that
a single call produces every witness needed by `RQOrbitPoolData.toBadCandidateLabels`,
`rq_ground_complement_of_pool`, and `rq_complement_in_generic`. -/
theorem exists_rq_full_cardinality_package
    (CM : M.Models ZFC)
    {w B P Idx U_t π : M.Domain}
    (hw : M.IsOmega w)
    (smallIdx : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) Idx w)
    (hπ : Fn0_d (M := M) Idx U_t π)
    (onto : ∀ U, M.mem U U_t →
      ∃ idx, M.mem idx Idx ∧
        M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) idx U π) :
    let Z := ZFC.models_zf_l CM
    let I := kp_pair_l (ZF.modelsKP Z)
    ∃ (P_w S_B W_B μ κ Y H θ : M.Domain),
      M.IsPowerSetOf P_w w ∧
      M.IsCartesianProduct I S_B w B ∧
      M.IsPowerSetOf W_B S_B ∧
      M.IsCardinal I μ ∧
      M.IsCardinal I κ ∧
      M.mem w κ ∧
      M.mem μ κ ∧
      M.CardinalLessOrEqual I P_w μ ∧
      M.CardinalLessOrEqual I W_B μ ∧
      M.CardinalLessOrEqual I U_t w ∧
      M.IsCartesianProduct I Y U_t P ∧
      Fseq_space_d I w Y H ∧
      M.IsOrdinal θ ∧
      (∃ z, M.mem z θ) ∧
      ¬ M.CardinalLessOrEqual I θ H := by
  let Z := ZFC.models_zf_l CM
  let I := kp_pair_l (ZF.modelsKP Z)
  obtain ⟨P_w, S_B, W_B, μ, κ, pow_w, prod_B, pow_B, card_μ, card_κ, wκ, μκ, le_w, le_B⟩ :=
    exists_rq_kappa_budget CM (B := B) hw
  have small : M.CardinalLessOrEqual I U_t w :=
    pool_small_of_surjection (Z := Z) CM smallIdx hπ onto
  obtain ⟨Y, pair⟩ := ZF.exists_cartesianProduct Z I U_t P
  obtain ⟨H, space⟩ := ZF.fseq_space_exists_l I Z hw Y
  obtain ⟨θ, hart⟩ := ZF.exists_hartogsNumber Z I H
  have bound : ¬ M.CardinalLessOrEqual I θ H :=
    hart.not_cardinalLessOrEqual (ZF.modelsKP Z)
  have ne : ∃ z, M.mem z θ := by
    apply Classical.byContradiction
    intro emp
    exact bound (ZF.exists_inclusionInjection Z I (fun i hi => (emp ⟨i, hi⟩).elim))
  exact ⟨P_w, S_B, W_B, μ, κ, Y, H, θ,
    pow_w, prod_B, pow_B, card_μ, card_κ, wκ, μκ, le_w, le_B,
    small, pair, space, hart.1, ne, bound⟩

/-- End-to-end packaging from `BoundedOrbitFamily` directly into
`RQGroundComplement`, using `exists_rq_kappa_budget`,
`pool_small_of_surjection`, and `rq_ground_complement_of_pool`. -/
theorem rq_ground_complement_of_bounded_orbit
    (CM : M.Models ZFC)
    {w R A B P U_t π Q_tree Y_tree T₀ : M.Domain}
    (real : Baire_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) w R)
    (build_d : ∀ κ, M.IsCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) κ →
      M.mem w κ →
      ∃ d : RQNodeData (M := M) w R A κ,
        ∃ fam : BoundedOrbitFamily (M := M) (ω := w) (P := P) d,
          (∀ U, M.mem U U_t ↔
            ∃ idx label n X f ν,
              M.mem idx fam.Idx ∧
              fam.OrbitSpec idx label n X f ∧
              Rd_entry_d (M := M) label ν d.G ∧
              Ed_push_d d.X X ν f U) ∧
          M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) fam.Idx w ∧
          Fn0_d (M := M) fam.Idx U_t π ∧
          (∀ U, M.mem U U_t →
            ∃ idx, M.mem idx fam.Idx ∧
              M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) idx U π))
    (measured_iff : ∀ x, Fn0_d w w x →
      (M.mem x A ↔ Td_measured_projection_d w P Q_tree T₀ U_t x))
    (proj₀_iff : ∀ x, Fn0_d w w x →
      (Tp_projection_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) w w Q_tree Y_tree T₀ x ↔
        M.mem x A)) :
    let Z := ZFC.models_zf_l CM
    let I := kp_pair_l (ZF.modelsKP Z)
    ∃ (P_w S_B W_B μ κ : M.Domain),
      M.IsPowerSetOf P_w w ∧
      M.IsCartesianProduct I S_B w B ∧
      M.IsPowerSetOf W_B S_B ∧
      M.IsCardinal I μ ∧
      M.IsCardinal I κ ∧
      M.mem w κ ∧
      M.mem μ κ ∧
      M.CardinalLessOrEqual I P_w μ ∧
      M.CardinalLessOrEqual I W_B μ ∧
      M.CardinalLessOrEqual I U_t w ∧
      Nonempty (RQGroundComplement Z w R A κ P U_t Q_tree Y_tree T₀) := by
  let Z := ZFC.models_zf_l CM
  let I := kp_pair_l (ZF.modelsKP Z)
  obtain ⟨P_w, S_B, W_B, μ, κ, pow_w, prod_B, pow_B, card_μ, card_κ, wκ, μκ, le_w, le_B⟩ :=
    exists_rq_kappa_budget CM (B := B) real.1
  obtain ⟨d, fam, pool_iff, smallIdx, hπ, onto⟩ := build_d κ card_κ wκ
  have pool : RQOrbitPoolData (M := M) (ω := w) (P := P) (U_t := U_t) d :=
    fam.toRQOrbitPoolData d pool_iff
  have small : M.CardinalLessOrEqual I U_t w :=
    pool_small_of_surjection (Z := Z) CM smallIdx hπ onto
  have gc : Nonempty (RQGroundComplement Z w R A κ P U_t Q_tree Y_tree T₀) :=
    rq_ground_complement_of_pool CM real d card_κ.1 wκ small pow_w le_w μκ
      pool measured_iff proj₀_iff
  exact ⟨P_w, S_B, W_B, μ, κ, pow_w, prod_B, pow_B, card_μ, card_κ, wκ, μκ, le_w, le_B, small, gc⟩

end UltimateL.Sealing.Measure
