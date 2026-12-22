import UltimateL_SteelRQAdapter
import UltimateL_SteelRQProjection

/-!
# Internal RQ Measure Pool (`U_t`), Countability, and Cardinality Setup

Provides:
1. `BoundedOrbitFamily`: bounding-set characterization of internal orbit measure pools
   (`U ∈ 𝒫(𝒫(H_words))`), with `pushforward_mem_bound` and `pushforward_unique`.
2. `pool_small_of_surjection`: proves `M.CardinalLessOrEqual I U_t ω` from countability
   of `Idx` via `ZFC.surjection_bound_l` + `ZF.exists_compositionInjection`.
3. `rq_bad_candidate_cardinality_setup`: constructs `(W, τ, Y, H, θ)` feeding
   `RQOrbitPoolData.toBadCandidateLabels` via `ZF.exists_powerSet`,
   `ZFC.cardinal_rep_l`, `ZF.fseq_space_exists_l`, and `ZF.exists_hartogsNumber`.
4. `exists_rq_kappa_budget`: selects a single cardinal `κ` strictly above `w`,
   `|𝒫(w)|`, and `|𝒫(w × B)|` for `rq_measured_complements_l` and
   `rq_forcing_complements_l`.
-/

namespace UltimateL.Sealing.Measure

open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal

universe u
variable {M : Structure.{u}}

section OrbitPool

variable (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- Bounding-set specification of an internal family of orbit pushforward measures
indexed by `Idx`, with all finite-word spaces contained in `H_words`. -/
structure BoundedOrbitFamily {w R A κ ω P : M.Domain}
    (d : RQNodeData (M := M) w R A κ) where
  Idx : M.Domain
  H_words : M.Domain
  OrbitSpec : M.Domain → M.Domain → M.Domain → M.Domain → M.Domain → Prop
  spec_unique : ∀ idx l₁ n₁ X₁ f₁ l₂ n₂ X₂ f₂,
    OrbitSpec idx l₁ n₁ X₁ f₁ →
    OrbitSpec idx l₂ n₂ X₂ f₂ →
      l₁ = l₂ ∧ n₁ = n₂ ∧ X₁ = X₂ ∧ f₁ = f₂
  spec_sound : ∀ idx label n X f,
    M.mem idx Idx →
    OrbitSpec idx label n X f →
      M.mem label w ∧
      M.mem n ω ∧
      Rq_words_d n P X ∧
      M.MemberSubset X H_words ∧
      Fn0_d (M := M) d.X X f

/-- Every pushforward measure `U` produced by `BoundedOrbitFamily` lies in
`P₂ = 𝒫(𝒫(H_words))`. -/
theorem BoundedOrbitFamily.pushforward_mem_bound
    {w R A κ ω P P₁ P₂ : M.Domain}
    {d : RQNodeData (M := M) w R A κ}
    (fam : BoundedOrbitFamily (M := M) (ω := ω) (P := P) d)
    (pow₁ : M.IsPowerSetOf P₁ fam.H_words)
    (pow₂ : M.IsPowerSetOf P₂ P₁)
    {idx label n X f ν U : M.Domain}
    (hidx : M.mem idx fam.Idx)
    (hspec : fam.OrbitSpec idx label n X f)
    (hpush : Ed_push_d d.X X ν f U) :
    M.mem U P₂ := by
  have hXsub : M.MemberSubset X fam.H_words :=
    (fam.spec_sound idx label n X f hidx hspec).2.2.2.1
  apply (pow₂ U).mpr
  intro B hBU
  have hBX : M.MemberSubset B X := ((hpush B).mp hBU).1
  exact (pow₁ B).mpr fun z hz => hXsub z (hBX z hz)

include Z in
/-- Extensional uniqueness: each `idx ∈ Idx` determines at most one measure `U`. -/
theorem BoundedOrbitFamily.pushforward_unique
    {w R A κ ω P : M.Domain}
    {d : RQNodeData (M := M) w R A κ}
    (fam : BoundedOrbitFamily (M := M) (ω := ω) (P := P) d)
    {idx l₁ n₁ X₁ f₁ ν₁ U₁ l₂ n₂ X₂ f₂ ν₂ U₂ : M.Domain}
    (h₁ : fam.OrbitSpec idx l₁ n₁ X₁ f₁)
    (h₂ : fam.OrbitSpec idx l₂ n₂ X₂ f₂)
    (e₁ : Rd_entry_d (M := M) l₁ ν₁ d.G)
    (e₂ : Rd_entry_d (M := M) l₂ ν₂ d.G)
    (p₁ : Ed_push_d d.X X₁ ν₁ f₁ U₁)
    (p₂ : Ed_push_d d.X X₂ ν₂ f₂ U₂) :
    U₁ = U₂ := by
  obtain ⟨rfl, rfl, rfl, rfl⟩ := fam.spec_unique _ _ _ _ _ _ _ _ _ h₁ h₂
  have hν : ν₁ = ν₂ := unique_edge d.measureGraph e₁ e₂
  subst ν₂
  exact Z.1.eq_of_same_members U₁ U₂ fun B => (p₁ B).trans (p₂ B).symm

/-- Instantiate `RQOrbitPoolData` from any internally realized pool `U_t` matching
a `BoundedOrbitFamily`. -/
theorem BoundedOrbitFamily.toRQOrbitPoolData
    {w R A κ ω P U_t : M.Domain}
    (d : RQNodeData (M := M) w R A κ)
    (fam : BoundedOrbitFamily (M := M) (ω := ω) (P := P) d)
    (pool_iff : ∀ U, M.mem U U_t ↔
      ∃ idx label n X f ν,
        M.mem idx fam.Idx ∧
        fam.OrbitSpec idx label n X f ∧
        Rd_entry_d (M := M) label ν d.G ∧
        Ed_push_d d.X X ν f U) :
    RQOrbitPoolData (M := M) (ω := ω) (P := P) (U_t := U_t) d := by
  refine ⟨?_⟩
  intro U hU
  obtain ⟨idx, label, n, X, f, ν, hidx, hspec, hedge, hpush⟩ := (pool_iff U).mp hU
  obtain ⟨hlabel, hnω, hwords, _hsub, hfn⟩ := fam.spec_sound idx label n X f hidx hspec
  let lbl : NodeIndex (M := M) w := ⟨label, hlabel⟩
  have hν : ν = d.measures lbl := unique_edge d.measureGraph hedge (d.measureRows lbl)
  rw [hν] at hpush
  exact ⟨lbl, n, X, f, hnω, hwords, hfn, hpush⟩

/-- Countability of `U_t`: if `Idx` injects into `ω` in `M` and `π : Idx ↠ U_t`,
then `U_t` injects into `ω` via `ZFC.surjection_bound_l` + `ZF.exists_compositionInjection`. -/
theorem pool_small_of_surjection
    (CM : M.Models ZFC)
    {Idx U_t π ω : M.Domain}
    (smallIdx : M.CardinalLessOrEqual I Idx ω)
    (hπ : Fn0_d (M := M) Idx U_t π)
    (onto : ∀ U, M.mem U U_t → ∃ idx, M.mem idx Idx ∧ M.PairMember I idx U π) :
    M.CardinalLessOrEqual I U_t ω := by
  let fn : M.IsSetFunctionFromTo I π Idx U_t := fn0_function_l (ZF.modelsKP Z) hπ
  obtain ⟨e, he_inj⟩ := ZFC.surjection_bound_l I CM fn onto
  obtain ⟨ι, hι_inj⟩ := smallIdx
  exact ZF.exists_compositionInjection Z I he_inj hι_inj

/-- Cardinality setup feeding `RQOrbitPoolData.toBadCandidateLabels`:
constructs `W, τ, Y, H, θ` in `M` from `CM : M.Models ZFC`, `hw : M.IsOmega ω`,
and `2^{ℵ₀} < κ`. -/
theorem rq_bad_candidate_cardinality_setup
    (CM : M.Models ZFC)
    {ω P U_t κ : M.Domain}
    (hw : M.IsOmega ω)
    (continuum_lt_κ : ∀ W τ,
      M.IsPowerSetOf W ω → M.IsCardinal I τ →
      M.CardinalLessOrEqual I W τ → M.mem τ κ) :
    ∃ W τ Y H θ,
      M.IsPowerSetOf W ω ∧
      M.CardinalLessOrEqual I W τ ∧
      M.mem τ κ ∧
      M.IsCartesianProduct I Y U_t P ∧
      Fseq_space_d I ω Y H ∧
      M.IsOrdinal θ ∧
      (∃ z, M.mem z θ) ∧
      ¬ M.CardinalLessOrEqual I θ H := by
  obtain ⟨W, power⟩ := ZF.exists_powerSet Z ω
  obtain ⟨τ, cardτ, fτ, bijτ⟩ := ZFC.cardinal_rep_l I CM W
  obtain ⟨gτ, revτ⟩ := ZF.exists_inverseBijection Z I bijτ
  have size : M.CardinalLessOrEqual I W τ := ⟨gτ, revτ.1⟩
  have τκ : M.mem τ κ := continuum_lt_κ W τ power cardτ size
  obtain ⟨Y, pair⟩ := ZF.exists_cartesianProduct Z I U_t P
  obtain ⟨H, space⟩ := ZF.fseq_space_exists_l I Z hw Y
  obtain ⟨θ, hart⟩ := ZF.exists_hartogsNumber Z I H
  have bound : ¬ M.CardinalLessOrEqual I θ H :=
    hart.not_cardinalLessOrEqual (ZF.modelsKP Z)
  have ne : ∃ z, M.mem z θ := by
    apply Classical.byContradiction
    intro emp
    exact bound (ZF.exists_inclusionInjection Z I (fun i hi => (emp ⟨i, hi⟩).elim))
  exact ⟨W, τ, Y, H, θ, power, size, τκ, pair, space, hart.1, ne, bound⟩

/-- End-to-end wrapper feeding an internally realized `BoundedOrbitFamily` pool
into `RQOrbitPoolData.toBadCandidateLabels`. -/
theorem BoundedOrbitFamily.toBadCandidateLabels
    (CM : M.Models ZFC)
    {w R A κ ω P U_t π Q T x : M.Domain}
    (d : RQNodeData (M := M) w R A κ)
    (oκ : M.IsOrdinal κ)
    (hw : M.IsOmega ω)
    (wκ : M.mem ω κ)
    (fam : BoundedOrbitFamily (M := M) (ω := ω) (P := P) d)
    (pool_iff : ∀ U, M.mem U U_t ↔
      ∃ idx label n X f ν,
        M.mem idx fam.Idx ∧
        fam.OrbitSpec idx label n X f ∧
        Rd_entry_d (M := M) label ν d.G ∧
        Ed_push_d d.X X ν f U)
    (smallIdx : M.CardinalLessOrEqual I fam.Idx ω)
    (hπ : Fn0_d (M := M) fam.Idx U_t π)
    (onto : ∀ U, M.mem U U_t → ∃ idx, M.mem idx fam.Idx ∧ M.PairMember I idx U π)
    (continuum_lt_κ : ∀ W τ,
      M.IsPowerSetOf W ω → M.IsCardinal I τ →
      M.CardinalLessOrEqual I W τ → M.mem τ κ)
    (no : ¬ Td_measured_projection_d ω P Q T U_t x) :
    ∃ θ C J K₀ S A',
      RQOrbitPoolData (M := M) (ω := ω) (P := P) (U_t := U_t) d ∧
      M.CardinalLessOrEqual I U_t ω ∧
      Rq_pool_quotients_d Z ω P θ U_t C J ∧
      (∀ t, M.mem t K₀ ↔
        (∃ m, M.mem m ω ∧ Fn0_d m U_t t) ∧
          Rq_candidate_d ω P Q T x t ∧ ∃ v, M.mem v t) ∧
      Rq_common_labels_d U_t θ K₀ J S A' := by
  have pool := fam.toRQOrbitPoolData d pool_iff
  have small : M.CardinalLessOrEqual I U_t ω :=
    pool_small_of_surjection (Z := Z) CM smallIdx hπ onto
  obtain ⟨W, τ, Y, H, θ, power, size, τκ, pair, space, oθ, ne, bound⟩ :=
    rq_bad_candidate_cardinality_setup (Z := Z) CM (U_t := U_t) (P := P) hw continuum_lt_κ
  obtain ⟨C, J, K₀, S, A', charts, nodes, labels⟩ :=
    RQOrbitPoolData.toBadCandidateLabels (M := M) Z CM d oκ hw
      small power size τκ pair space oθ ne bound wκ pool no
  exact ⟨θ, C, J, K₀, S, A', pool, small, charts, nodes, labels⟩

end OrbitPool

/-- Choose a single cardinal `κ` strictly above `w`, `|𝒫(w)|`, and `|𝒫(w × B)|`,
along with the witness sets required by `rq_measured_complements_l` and
`rq_forcing_complements_l`. -/
theorem exists_rq_kappa_budget
    (CM : M.Models ZFC) {w B : M.Domain} (hw : M.IsOmega w) :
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
      M.CardinalLessOrEqual I W_B μ := by
  let Z := ZFC.models_zf_l CM
  let kp := ZF.modelsKP Z
  let I := kp_pair_l kp
  obtain ⟨P_w, pow_w⟩ := ZF.exists_powerSet Z w
  obtain ⟨S_B, prod_B⟩ := ZF.exists_cartesianProduct Z I w B
  obtain ⟨W_B, pow_B⟩ := ZF.exists_powerSet Z S_B
  obtain ⟨τ_w, card_w, f_w, bij_w⟩ := ZFC.cardinal_rep_l I CM P_w
  obtain ⟨g_w, rev_w⟩ := ZF.exists_inverseBijection Z I bij_w
  obtain ⟨τ_B, card_B, f_B, bij_B⟩ := ZFC.cardinal_rep_l I CM W_B
  obtain ⟨g_B, rev_B⟩ := ZF.exists_inverseBijection Z I bij_B
  have le_ww : M.CardinalLessOrEqual I P_w τ_w := ⟨g_w, rev_w.1⟩
  have le_BB : M.CardinalLessOrEqual I W_B τ_B := ⟨g_B, rev_B.1⟩
  obtain ⟨μ, card_μ, le_w, le_B⟩ :
      ∃ μ, M.IsCardinal I μ ∧
        M.CardinalLessOrEqual I P_w μ ∧
        M.CardinalLessOrEqual I W_B μ := by
    rcases card_w.1.trichotomy Z.1 card_B.1
        (KP.difference_exists_d kp) (KP.intersection_exists_d kp τ_w τ_B) with
      heq | hlt | hgt
    · have hτ : τ_w = τ_B := Z.1.eq_of_same_members τ_w τ_B heq
      refine ⟨τ_B, card_B, ?_, le_BB⟩
      rw [← hτ]; exact le_ww
    · have sub : M.MemberSubset τ_w τ_B := card_B.1.transitive.memberSubset hlt
      obtain ⟨id_sub, inj_sub⟩ := ZF.exists_inclusionInjection Z I sub
      exact ⟨τ_B, card_B, ZF.exists_compositionInjection Z I rev_w.1 inj_sub, le_BB⟩
    · have sub : M.MemberSubset τ_B τ_w := card_w.1.transitive.memberSubset hgt
      obtain ⟨id_sub, inj_sub⟩ := ZF.exists_inclusionInjection Z I sub
      exact ⟨τ_w, card_w, le_ww, ZF.exists_compositionInjection Z I rev_B.1 inj_sub⟩
  have ow := hw.isOrdinal kp
  obtain ⟨κ, card_κ, wκ, μκ⟩ : ∃ κ, M.IsCardinal I κ ∧ M.mem w κ ∧ M.mem μ κ := by
    rcases ow.trichotomy Z.1 card_μ.1
        (KP.difference_exists_d kp) (KP.intersection_exists_d kp w μ) with
      heq | hlt | hgt
    · obtain ⟨κ, card_κ, μκ⟩ := ZF.exists_cardinalAbove Z I card_μ.1
      exact ⟨κ, card_κ, Z.1.eq_of_same_members w μ heq ▸ μκ, μκ⟩
    · obtain ⟨κ, card_κ, μκ⟩ := ZF.exists_cardinalAbove Z I card_μ.1
      exact ⟨κ, card_κ, card_κ.1.transitive μ μκ w hlt, μκ⟩
    · obtain ⟨κ, card_κ, wκ⟩ := ZF.exists_cardinalAbove Z I ow
      exact ⟨κ, card_κ, wκ, card_κ.1.transitive w wκ μ hgt⟩
  exact ⟨P_w, S_B, W_B, μ, κ, pow_w, prod_B, pow_B, card_μ, card_κ, wκ, μκ, le_w, le_B⟩

end UltimateL.Sealing.Measure
