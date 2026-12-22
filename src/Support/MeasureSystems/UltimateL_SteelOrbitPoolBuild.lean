import UltimateL_SteelInternalOrbit
import UltimateL_SteelOrbitPool
import UltimateL_SteelOrbitRecursion

/-!
# Constructing `BoundedOrbitFamily` and `RQOrbitPoolData` from `RQNodeData`

Combines:
- `RQNodeData` (`UltimateL_SteelRQAdapter.lean`),
- `internal_orbit_family_exists` and `internal_orbit_measure_prefix_rq_project`
  (`UltimateL_SteelInternalOrbit.lean`),
- `BoundedOrbitFamily`, `pool_small_of_surjection`, and `RQOrbitPoolData.toCompletePool`
  (`UltimateL_SteelOrbitPool.lean`),
- `Projects.toEdPush` (`UltimateL_SteelRQProjection.lean`), and
- `orbitIter_exists` (`UltimateL_SteelOrbitRecursion.lean`).

Main results (zero `sorry`, zero new axioms):
1. `RQNodeData.buildOrbitPool`: constructs the ambient word space `S`, the
   internal orbit-word family `W : ω → (X → X^n)`, the index set `Idx = w × ω`,
   the measure pool `U_t ⊆ 𝒫(𝒫(S))`, the surjection `π : Idx ↠ U_t`, a
   `BoundedOrbitFamily`, and an `RQOrbitPoolData` witness (all purely inside `M`).
2. `RQNodeData.buildOrbitPool_toCompletePool`: converts the constructed pool
   directly into `Rq_complete_pool_d ω d.X κ U_t`.
3. `RQNodeData.buildOrbitPool_prefix_rq_project`: for any adjacent pair of
   internal lengths `m, n ∈ ω` with `M.SuccessorOf n m` and any `Projects` pair of
   node measures, the constructed orbit pushforwards satisfy
   `Rq_project_at_d d.X m n νm νn`.
4. `RQNodeData.withOrbitIter`: packages `RQNodeData` together with its internal
   `ω`-iterate family `H : ω → X^X` from `orbitIter_exists`.
-/

namespace UltimateL.Sealing.Measure

open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal

universe u
variable {M : Structure.{u}}

section Predicates

variable (K : M.Models KP)

/-- First-order specification of the pushforward relation `U = f_* ν` on `X → Y`. -/
set_predicate EdPushSpec_d / edPushSpec_m (X Y ν f U) in M using K.1, (kp_pair_l K) :=
  ⟪∀ A, A ∈ U ↔
    A ⊆ Y ∧ ∃ B ∈ ν, ∀ x, x ∈ B ↔ x ∈ X ∧ ∃ y ∈ A, rd_entry0_sat_l(x, y, f)⟫

/-- First-order specification of a single row `(idx, U)` in the internal orbit
measure pool: `idx = (label, n) ∈ w × ω`, `g` is the internal orbit map `X → X^n`
stored in `W`, `ν` is the measure assigned to `label` in `G`, and `U = g_* ν`. -/
set_predicate OrbitPoolRow_d / orbitPoolRow_m (w ω X W G idx U) in M using K.1, (kp_pair_l K) :=
  ⟪∃ label ∈ w, ∃ n ∈ ω, ∃ Xn g ν,
    kpair0_sat_l(idx, label, n) ∧
    IsOrbitSlice_d(X, W, n, g) ∧
    (∀ u, u ∈ Xn ↔ fn0_sat_l(n, X, u)) ∧
    rd_entry0_sat_l(label, ν, G) ∧
    EdPushSpec_d(X, Xn, ν, g, U)⟫

end Predicates

section Build

variable (Z : M.Models ZF)
include Z
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- Attach the internal `ω`-iterate family `H : ω → X^X` (`n ↦ p^n`) from
`UltimateL_SteelOrbitRecursion.lean` to any `RQNodeData`. -/
theorem RQNodeData.withOrbitIter
    {w R A κ ω : M.Domain}
    (hw : M.IsOmega ω)
    (d : RQNodeData (M := M) w R A κ) :
    ∃ E H,
      M.IsFunctionSpace I E d.X d.X ∧
      Fn0_d (M := M) ω E H ∧
      (∀ e r, (∀ z, ¬ M.mem z e) → Rd_entry_d (M := M) e r H →
        IsIdGraph (M := M) d.X r) ∧
      (∀ n m, M.mem n ω → M.SuccessorOf m n →
        ∀ r s, Rd_entry_d (M := M) n r H → Rd_entry_d (M := M) m s H →
          IsCompRight (M := M) d.p r s) :=
  orbitIter_exists Z hw d.projection

/-- Main Round 2 construction: from `RQNodeData` and an internal `ω`
(possibly nonstandard), build the internal orbit-word family `W`, the index
product `Idx = w × ω`, the internal measure pool `U_t ⊆ 𝒫(𝒫(S))`, the
surjection `π : Idx ↠ U_t`, the `BoundedOrbitFamily`, and the
`RQOrbitPoolData` witness. -/
theorem RQNodeData.buildOrbitPool
    {w R A κ ω : M.Domain}
    (hw : M.IsOmega ω)
    (d : RQNodeData (M := M) w R A κ) :
    ∃ (S W Idx U_t π : M.Domain)
      (fam : BoundedOrbitFamily (M := M) (ω := ω) (P := d.X) d),
      Fseq_space_d I ω d.X S ∧
      M.IsSequenceOfLength I W ω ∧
      M.IsCartesianProduct I Idx w ω ∧
      fam.Idx = Idx ∧
      fam.H_words = S ∧
      Fn0_d (M := M) Idx U_t π ∧
      (∀ U, M.mem U U_t → ∃ idx, M.mem idx Idx ∧ M.PairMember I idx U π) ∧
      RQOrbitPoolData (M := M) (ω := ω) (P := d.X) (U_t := U_t) d := by
  let kp := ZF.modelsKP Z
  obtain ⟨S, W, space, hWseq, hslice, _hbase, _hstep⟩ :=
    internal_orbit_family_exists Z hw d.projection
  obtain ⟨Idx, hIdx⟩ := ZF.exists_cartesianProduct Z I w ω
  obtain ⟨P₁, hP₁⟩ := ZF.exists_powerSet Z S
  obtain ⟨P₂, hP₂⟩ := ZF.exists_powerSet Z P₁
  -- Every `n ∈ ω` yields a unique `(Xn, g)` with `IsOrbitSlice_d d.X W n g` and `Xn ⊆ S`.
  have slice_unique : ∀ n X₁ g₁ X₂ g₂,
      M.mem n ω →
      IsOrbitSlice_d d.X W n g₁ →
      (∀ u, M.mem u X₁ ↔ M.IsSetFunctionFromTo I u n d.X) →
      IsOrbitSlice_d d.X W n g₂ →
      (∀ u, M.mem u X₂ ↔ M.IsSetFunctionFromTo I u n d.X) →
      X₁ = X₂ ∧ g₁ = g₂ := by
    intro n X₁ g₁ X₂ g₂ _ hs₁ hX₁ hs₂ hX₂
    have hg : g₁ = g₂ := hWseq.2.1.2 n g₁ g₂ hs₁.1 hs₂.1
    have hX : X₁ = X₂ := Z.1.eq_of_same_members X₁ X₂ fun u => (hX₁ u).trans (hX₂ u).symm
    exact ⟨hX, hg⟩
  -- For every `(label, n) ∈ w × ω`, the pushforward `U = g_* ν` exists, is unique, and lies in `P₂`.
  have row_total : ∀ idx, M.mem idx Idx →
      ∃ U, M.mem U P₂ ∧ OrbitPoolRow_d w ω d.X W d.G idx U := by
    intro idx hidx
    obtain ⟨label, hlabel, n, hnω, hpair⟩ := (hIdx idx).mp hidx
    obtain ⟨g, hslice_ng⟩ := hslice n hnω
    obtain ⟨Xn, hXn_raw, hgn_raw⟩ := hslice_ng.2
    have hXn_fn : ∀ u, M.mem u Xn ↔ M.IsSetFunctionFromTo I u n d.X :=
      fun u => (hXn_raw u).trans ⟨fn0_function_l kp, fn0_of_function_l kp⟩
    let lbl : NodeIndex (M := M) w := ⟨label, hlabel⟩
    have hedge : Rd_entry_d (M := M) label (d.measures lbl) d.G := d.measureRows lbl
    obtain ⟨U, hpush, _maxU⟩ := ed_push_measure_l Z (d.good lbl).1 hgn_raw
    have hXsub : M.MemberSubset Xn S := fun u hu =>
      (space u).mpr ⟨n, hnω, (hXn_fn u).mp hu⟩
    have hU_P₂ : M.mem U P₂ := by
      apply (hP₂ U).mpr
      intro B hBU
      have hBX : M.MemberSubset B Xn := ((hpush B).mp hBU).1
      exact (hP₁ B).mpr fun z hz => hXsub z (hBX z hz)
    refine ⟨U, hU_P₂, label, hlabel, n, hnω, Xn, g, d.measures lbl,
      hpair, hslice_ng, hXn_raw, hedge, hpush⟩
  have row_unique : ∀ idx U₁ U₂,
      OrbitPoolRow_d w ω d.X W d.G idx U₁ →
      OrbitPoolRow_d w ω d.X W d.G idx U₂ →
      U₁ = U₂ := by
    intro idx U₁ U₂ h₁ h₂
    obtain ⟨l₁, _, n₁, hn₁, X₁, g₁, ν₁, hp₁, hs₁, hX₁, he₁, hu₁⟩ := h₁
    obtain ⟨l₂, _, n₂, hn₂, X₂, g₂, ν₂, hp₂, hs₂, hX₂, he₂, hu₂⟩ := h₂
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M hp₁ hp₂
    have hX₁_fn : ∀ u, M.mem u X₁ ↔ M.IsSetFunctionFromTo I u n₁ d.X :=
      fun u => (hX₁ u).trans ⟨fn0_function_l kp, fn0_of_function_l kp⟩
    have hX₂_fn : ∀ u, M.mem u X₂ ↔ M.IsSetFunctionFromTo I u n₁ d.X :=
      fun u => (hX₂ u).trans ⟨fn0_function_l kp, fn0_of_function_l kp⟩
    obtain ⟨rfl, rfl⟩ := slice_unique n₁ X₁ g₁ X₂ g₂ hn₁ hs₁ hX₁_fn hs₂ hX₂_fn
    have hν : ν₁ = ν₂ := unique_edge d.measureGraph he₁ he₂
    subst ν₂
    exact Z.1.eq_of_same_members U₁ U₂ fun B => (hu₁ B).trans (hu₂ B).symm
  -- Form the internal pool `U_t ⊆ P₂` and the internal surjection `π : Idx ↠ U_t`.
  obtainₛ U_t, hU_t :=
    ⟪U ∈ P₂ | ∃ idx ∈ Idx, OrbitPoolRow_d(w, ω, d.X, W, d.G, idx, U)⟫ using I
  obtainₛ π, fπ, eπ :=
    ⟪idx ∈ Idx ↦ U ∈ U_t | U ∈ U_t ∧ OrbitPoolRow_d(w, ω, d.X, W, d.G, idx, U)⟫ using I
  case total =>
    intro idx hidx
    obtain ⟨U, hU_P₂, hrow⟩ := row_total idx hidx
    exact ⟨U, (hU_t U).mpr ⟨hU_P₂, idx, hidx, hrow⟩, hrow⟩
  -- Package the `BoundedOrbitFamily`.
  let OrbitSpec : M.Domain → M.Domain → M.Domain → M.Domain → M.Domain → Prop :=
    fun idx label n Xn g =>
      M.mem label w ∧
      M.mem n ω ∧
      KPair_d M idx label n ∧
      IsOrbitSlice_d d.X W n g ∧
      (∀ u, M.mem u Xn ↔ M.IsSetFunctionFromTo I u n d.X)
  let fam : BoundedOrbitFamily (M := M) (ω := ω) (P := d.X) d :=
    { Idx := Idx
      H_words := S
      OrbitSpec := OrbitSpec
      spec_unique := by
        intro idx l₁ n₁ X₁ g₁ l₂ n₂ X₂ g₂ h₁ h₂
        obtain ⟨_, hn₁, hp₁, hs₁, hX₁⟩ := h₁
        obtain ⟨_, _, hp₂, hs₂, hX₂⟩ := h₂
        obtain ⟨rfl, rfl⟩ := kpair_injective_l M hp₁ hp₂
        obtain ⟨rfl, rfl⟩ := slice_unique n₁ X₁ g₁ X₂ g₂ hn₁ hs₁ hX₁ hs₂ hX₂
        exact ⟨rfl, rfl, rfl, rfl⟩
      spec_sound := by
        intro idx label n Xn g _ hspec
        obtain ⟨hl, hn, _, hs, hX⟩ := hspec
        have hwords : Rq_words_d n d.X Xn := (rq_words_l Z).mpr hX
        obtain ⟨Xn', hXn'_raw, hgn'⟩ := hs.2
        have hXn'_fn : ∀ u, M.mem u Xn' ↔ M.IsSetFunctionFromTo I u n d.X :=
          fun u => (hXn'_raw u).trans ⟨fn0_function_l kp, fn0_of_function_l kp⟩
        have hEq : Xn' = Xn := Z.1.eq_of_same_members Xn' Xn fun u => (hXn'_fn u).trans (hX u).symm
        subst Xn'
        have hXsub : M.MemberSubset Xn S := fun u hu =>
          (space u).mpr ⟨n, hn, (hX u).mp hu⟩
        exact ⟨hl, hn, hwords, hXsub, hgn'⟩ }
  -- Verify `pool_iff` linking `U_t` to `fam`.
  have pool_iff : ∀ U, M.mem U U_t ↔
      ∃ idx label n Xn g ν,
        M.mem idx fam.Idx ∧
        fam.OrbitSpec idx label n Xn g ∧
        Rd_entry_d (M := M) label ν d.G ∧
        Ed_push_d d.X Xn ν g U := by
    intro U
    constructor
    · intro hU
      obtain ⟨_, idx, hidx, label, hl, n, hn, Xn, g, ν, hp, hs, hXraw, he, hpush⟩ :=
        (hU_t U).mp hU
      have hX : ∀ u, M.mem u Xn ↔ M.IsSetFunctionFromTo I u n d.X :=
        fun u => (hXraw u).trans ⟨fn0_function_l kp, fn0_of_function_l kp⟩
      exact ⟨idx, label, n, Xn, g, ν, hidx, ⟨hl, hn, hp, hs, hX⟩, he, hpush⟩
    · rintro ⟨idx, label, n, Xn, g, ν, hidx, hspec, he, hpush⟩
      obtain ⟨hl, hn, hp, hs, hX⟩ := hspec
      have hXraw : ∀ u, M.mem u Xn ↔ Fn0_d n d.X u :=
        fun u => (hX u).trans ⟨fn0_of_function_l kp, fn0_function_l kp⟩
      have hXsub : M.MemberSubset Xn S := fun u hu =>
        (space u).mpr ⟨n, hn, (hX u).mp hu⟩
      have hU_P₂ : M.mem U P₂ := by
        apply (hP₂ U).mpr
        intro B hBU
        have hBX : M.MemberSubset B Xn := ((hpush B).mp hBU).1
        exact (hP₁ B).mpr fun z hz => hXsub z (hBX z hz)
      exact (hU_t U).mpr
        ⟨hU_P₂, idx, hidx, label, hl, n, hn, Xn, g, ν, hp, hs, hXraw, he, hpush⟩
  have pool : RQOrbitPoolData (M := M) (ω := ω) (P := d.X) (U_t := U_t) d :=
    fam.toRQOrbitPoolData d pool_iff
  have onto : ∀ U, M.mem U U_t → ∃ idx, M.mem idx Idx ∧ M.PairMember I idx U π := by
    intro U hU
    obtain ⟨_, idx, hidx, hrow⟩ := (hU_t U).mp hU
    exact ⟨idx, hidx, (eπ idx U).mpr ⟨hidx, hU, hrow⟩⟩
  exact ⟨S, W, Idx, U_t, π, fam, space, hWseq, hIdx, rfl, rfl,
    fn0_of_function_l kp fπ, onto, pool⟩

/-- Corollary: the constructed internal orbit pool immediately satisfies
`Rq_complete_pool_d ω d.X κ U_t`. -/
theorem RQNodeData.buildOrbitPool_toCompletePool
    {w R A κ ω : M.Domain}
    (oκ : M.IsOrdinal κ)
    (hw : M.IsOmega ω)
    (d : RQNodeData (M := M) w R A κ) :
    ∃ (S W Idx U_t π : M.Domain),
      Fseq_space_d I ω d.X S ∧
      M.IsSequenceOfLength I W ω ∧
      M.IsCartesianProduct I Idx w ω ∧
      Fn0_d (M := M) Idx U_t π ∧
      (∀ U, M.mem U U_t → ∃ idx, M.mem idx Idx ∧ M.PairMember I idx U π) ∧
      Rq_complete_pool_d ω d.X κ U_t := by
  obtain ⟨S, W, Idx, U_t, π, _fam, space, hWseq, hIdx, _, _, hπ, onto, pool⟩ :=
    d.buildOrbitPool Z hw
  exact ⟨S, W, Idx, U_t, π, space, hWseq, hIdx, hπ, onto,
    RQOrbitPoolData.toCompletePool (M := M) Z d oκ pool⟩

/-- Prefix projection bridge at internal lengths: for any `m, n ∈ ω` with
`M.SuccessorOf n m`, any internal orbit slices `gm : X → X^m` and `gn : X → X^n`
satisfying the recursion step law, and any `Projects` pair of node measures
`ν_m, ν_n`, the orbit pushforwards satisfy `Rq_project_at_d d.X m n νm νn`. -/
theorem RQNodeData.buildOrbitPool_prefix_rq_project
    {w R A κ : M.Domain}
    (d : RQNodeData (M := M) w R A κ)
    {m n Xm Xn gm gn t νm νn : M.Domain}
    (l_m l_n : NodeIndex (M := M) w)
    (hproj : Projects (M := M) (d.measures l_m) (d.measures l_n) d.p)
    (short : Rq_words_d m d.X Xm) (long : Rq_words_d n d.X Xn)
    (hgm : Fn0_d d.X Xm gm) (hgn : Fn0_d d.X Xn gn)
    (ht : Fn0_d Xn Xm t)
    (prefixLaw : ∀ a b, Rd_entry_d a b t ↔
      M.mem a Xn ∧ M.mem b Xm ∧ M.MemberSubset b a)
    (stepLaw : ∀ x s, Rd_entry_d x s gn ↔
      M.mem x d.X ∧ ∃ y r,
        Rd_entry_d x y d.p ∧
        Rd_entry_d y r gm ∧
        OrbitSnoc_d (ZF.modelsKP Z) m r x s)
    (hpush_m : Ed_push_d d.X Xm (d.measures l_m) gm νm)
    (hpush_n : Ed_push_d d.X Xn (d.measures l_n) gn νn) :
    Rq_project_at_d d.X m n νm νn := by
  have hpush_p : Ed_push_d d.X d.X (d.measures l_n) d.p (d.measures l_m) :=
    hproj.toEdPush Z (d.good l_m).1 (d.good l_n).1 d.projection
  obtain ⟨νm', push_m', max_m⟩ := ed_push_measure_l Z (d.good l_m).1 hgm
  have eq_m : νm = νm' := Z.1.eq_of_same_members νm νm' fun B => (hpush_m B).trans (push_m' B).symm
  rw [eq_m]
  exact internal_orbit_measure_prefix_rq_project Z short long d.projection hgm hgn ht
    prefixLaw stepLaw max_m.1 hpush_p push_m' hpush_n

end Build

end UltimateL.Sealing.Measure
