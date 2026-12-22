import UltimateL_SteelOrbitPoolBuild
import UltimateL_SteelLabelTower
import YesMetaZFC.SetTheory.LargeCardinal.Demand.MarkedRepresentation

/-!
# Constructing the internal measure tower `N : ω → U_t` for `Td_measured_projection_d`

Combines:
- `InternalLabelMaps` and `InternalRealTower` (`UltimateL_SteelLabelTower.lean`),
- `internal_orbit_family_exists` and `internal_orbit_measure_prefix_rq_project`
  (`UltimateL_SteelInternalOrbit.lean`),
- `OrbitPoolRow_d`, `EdPushSpec_d`, `BoundedOrbitFamily`, and `RQOrbitPoolData`
  (`UltimateL_SteelOrbitPoolBuild.lean` / `UltimateL_SteelOrbitPool.lean`), and
- `Td_coherent_tower_d`, `Td_section_test_d`, and `Td_measured_projection_d`
  (`YesMetaZFC.SetTheory.LargeCardinal.Demand.MarkedRepresentation`).

Given `Z : M.Models ZF`, `hw : M.IsOmega ω` (possibly nonstandard),
`real : Baire_d I ω R`, `d : RQNodeData (M := M) ω R A κ`,
`m : InternalLabelMaps d`, `hx : M.mem x R`, and `tw : InternalRealTower d m x`:

1. `pairTower : ω → Idx` sends each internal `n ∈ ω` to `(L(x ↾ n), n) ∈ ω × ω`.
2. `U_t ⊆ 𝒫(𝒫(S))` and `π : Idx ↠ U_t` are constructed with the exact
   `OrbitPoolRow_d` characterization exposed (`eπ`).
3. `N := π ∘ pairTower : ω → U_t` (`Fn0_d ω U_t N`) is constructed inside `M`,
   and for every internal `n ∈ ω`, `N(n)` is the pushforward of
   `d.measures (L(x ↾ n))` along the length-`n` internal orbit map `g_n : d.X → d.X^n`.
4. Stepwise `Rq_project_at_d d.X k sk (N(k)) (N(sk))` holds for every internal
   `k, sk ∈ ω` with `M.SuccessorOf sk k`, via `tw.labelTower_step`, `d.projects`,
   `Projects.toEdPush`, and `internal_orbit_measure_prefix_rq_project`.
5. Full coherence `Td_coherent_tower_d d.X N` holds over all pairs `n ⊆ m` in `ω`
   by internal `ω`-induction (`hw.induction`) on `m`.
6. `InternalRealTower.buildTdTower_toMeasuredProjection` packages `N` into
   `Td_measured_projection_d ω d.X Q D U_t x`, isolating the exact two remaining
   obligations: `Td_section_test_d` (measure-one sections) and tower completeness.
-/

namespace UltimateL.Sealing.Measure

open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal

universe u
variable {M : Structure.{u}}

section Predicates

variable (K : M.Models KP)

/-- First-order specification of the pairing map `k ↦ (L(k), k)` from `ω` into `ω × ω`. -/
set_predicate PairTowerRow_d / pairTowerRow_m (L k idx) in M using K.1, (kp_pair_l K) :=
  ⟪∃ label, rd_entry0_sat_l(k, label, L) ∧ kpair0_sat_l(idx, label, k)⟫

end Predicates

section Build

variable (Z : M.Models ZF)
include Z
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- Two functions with the same domain `k` and codomain `X` are equal whenever
one is a subset of the other. -/
private theorem fn0_mem_subset_eq {k X r y : M.Domain}
    (fr : Fn0_d (M := M) k X r) (fy : Fn0_d (M := M) k X y)
    (hsub : M.MemberSubset r y) :
    r = y := by
  let kp := ZF.modelsKP Z
  have hfr := fn0_function_l kp fr
  have hfy := fn0_function_l kp fy
  apply Z.1.eq_of_same_members
  intro p
  constructor
  · exact hsub p
  · intro hp
    obtain ⟨i, v, hip⟩ := hfy.1.1 p hp
    have hivy : M.PairMember I i v y := ⟨p, hip, hp⟩
    have hi : M.mem i k := (hfy.2.1 i).mpr ⟨v, hivy⟩
    obtain ⟨v', p', hp', hp'r⟩ := (hfr.2.1 i).mp hi
    have hv'y : M.PairMember I i v' y := ⟨p', hp', hsub p' hp'r⟩
    have hvv' : v' = v := hfy.1.2 i v' v hv'y hivy
    subst hvv'
    have hpp' : p' = p := I.unique hp' hip
    exact hpp' ▸ hp'r

/-- Helper: `Rq_project_at_d` immediately yields the `Td_coherent_tower_d`
step condition at a single pair `(m, n)`. -/
private theorem coherent_step_of_rq_project
    {P m n νm νn : M.Domain}
    (hproj : Rq_project_at_d P m n νm νn) :
    ∃ X Y, (∀ a, M.mem a X ↔ Fn0_d m P a) ∧ (∀ a, M.mem a Y ↔ Fn0_d n P a) ∧
      ∀ D, M.MemberSubset D X → ∃ E,
        (∀ y, M.mem y E ↔ M.mem y Y ∧ ∃ r, M.mem r D ∧ M.MemberSubset r y) ∧
        (M.mem D νm ↔ M.mem E νn) := by
  obtain ⟨X, Y, hX, hY, hstep⟩ := hproj
  exact ⟨X, Y, (rq_words_l Z).mp hX |> fun h u => (h u).trans ⟨fn0_of_function_l (ZF.modelsKP Z), fn0_function_l (ZF.modelsKP Z)⟩,
    (rq_words_l Z).mp hY |> fun h u => (h u).trans ⟨fn0_of_function_l (ZF.modelsKP Z), fn0_function_l (ZF.modelsKP Z)⟩,
    hstep⟩

/-- Construct a real's measure sequence from a previously fixed orbit
family. The pool rows depend on that family and the node measures. -/
theorem InternalRealTower.buildTdTower_from_orbit
    {ω R A κ x : M.Domain}
    (hw : M.IsOmega ω)
    (real : Baire_d I ω R)
    (d : RQNodeData (M := M) ω R A κ)
    (m : InternalLabelMaps (M := M) d)
    (hx : M.mem x R)
    (tw : InternalRealTower (M := M) d m x)
    {S W : M.Domain}
    (space : Fseq_space_d I ω d.X S)
    (hWseq : M.IsSequenceOfLength I W ω)
    (hslice : ∀ n, M.mem n ω → ∃ g, IsOrbitSlice_d d.X W n g)
    (hstep : ∀ k sk gk gsk, M.mem k ω → M.mem sk ω → M.SuccessorOf sk k →
      Rd_entry_d (M := M) k gk W → Rd_entry_d (M := M) sk gsk W →
      ∀ a v, Rd_entry_d (M := M) a v gsk ↔
        M.mem a d.X ∧ ∃ y r, Rd_entry_d (M := M) a y d.p ∧
          Rd_entry_d (M := M) y r gk ∧ OrbitSnoc_d (ZF.modelsKP Z) k r a v) :
    ∃ (Idx U_t π pairTower N : M.Domain)
      (fam : BoundedOrbitFamily (M := M) (ω := ω) (P := d.X) d),
      M.IsCartesianProduct I Idx ω ω ∧
      fam.Idx = Idx ∧
      fam.H_words = S ∧
      Fn0_d (M := M) Idx U_t π ∧
      (∀ idx U, Rd_entry_d (M := M) idx U π ↔
        M.mem idx Idx ∧ M.mem U U_t ∧ OrbitPoolRow_d ω ω d.X W d.G idx U) ∧
      (∀ U, M.mem U U_t → ∃ idx, M.mem idx Idx ∧ M.PairMember I idx U π) ∧
      Fn0_d (M := M) ω Idx pairTower ∧
      (∀ n idx, Rd_entry_d (M := M) n idx pairTower ↔
        M.mem n ω ∧ M.mem idx Idx ∧ PairTowerRow_d tw.labelTower n idx) ∧
      Fn0_d (M := M) ω U_t N ∧
      (∀ n U, Rd_entry_d (M := M) n U N ↔
        ∃ label Xn g ν,
          M.mem n ω ∧
          Rd_entry_d (M := M) n label tw.labelTower ∧
          IsOrbitSlice_d d.X W n g ∧
          (∀ u, M.mem u Xn ↔ Fn0_d n d.X u) ∧
          Rd_entry_d (M := M) label ν d.G ∧
          Ed_push_d d.X Xn ν g U) ∧
      (∀ k sk νk νsk,
        M.mem k ω → M.mem sk ω → M.SuccessorOf sk k →
        Rd_entry_d (M := M) k νk N → Rd_entry_d (M := M) sk νsk N →
        Rq_project_at_d d.X k sk νk νsk) ∧
      Td_coherent_tower_d d.X N ∧
      RQOrbitPoolData (M := M) (ω := ω) (P := d.X) (U_t := U_t) d := by
  let kp := ZF.modelsKP Z
  obtain ⟨Idx, hIdx⟩ := ZF.exists_cartesianProduct Z I ω ω
  obtain ⟨P₁, hP₁⟩ := ZF.exists_powerSet Z S
  obtain ⟨P₂, hP₂⟩ := ZF.exists_powerSet Z P₁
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
  have row_total : ∀ idx, M.mem idx Idx →
      ∃ U, M.mem U P₂ ∧ OrbitPoolRow_d ω ω d.X W d.G idx U := by
    intro idx hidx
    obtain ⟨label, hlabel, n, hnω, hpair⟩ := (hIdx idx).mp hidx
    obtain ⟨g, hslice_ng⟩ := hslice n hnω
    obtain ⟨Xn, hXn_raw, hgn_raw⟩ := hslice_ng.2
    have hXn_fn : ∀ u, M.mem u Xn ↔ M.IsSetFunctionFromTo I u n d.X :=
      fun u => (hXn_raw u).trans ⟨fn0_function_l kp, fn0_of_function_l kp⟩
    let lbl : NodeIndex (M := M) ω := ⟨label, hlabel⟩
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
      OrbitPoolRow_d ω ω d.X W d.G idx U₁ →
      OrbitPoolRow_d ω ω d.X W d.G idx U₂ →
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
    ⟪U ∈ P₂ | ∃ idx ∈ Idx, OrbitPoolRow_d(ω, ω, d.X, W, d.G, idx, U)⟫ using I
  obtainₛ π, fπ, eπ :=
    ⟪idx ∈ Idx ↦ U ∈ U_t | U ∈ U_t ∧ OrbitPoolRow_d(ω, ω, d.X, W, d.G, idx, U)⟫ using I
  case total =>
    intro idx hidx
    obtain ⟨U, hU_P₂, hrow⟩ := row_total idx hidx
    exact ⟨U, (hU_t U).mpr ⟨hU_P₂, idx, hidx, hrow⟩, hrow⟩
  -- Construct `pairTower : ω → Idx`, sending `n ↦ (L(x ↾ n), n)`.
  obtainₛ pairTower, fpt, ept :=
    ⟪n ∈ ω ↦ idx ∈ Idx | idx ∈ Idx ∧ PairTowerRow_d(tw.labelTower, n, idx)⟫ using I
  case total =>
    intro n hn
    obtain ⟨label, hlabel, hnl⟩ := (fn0_function_l kp tw.labelTowerFn).2.2 n hn
    obtain ⟨idx, hpair⟩ := I.total label n
    have hidx : M.mem idx Idx := (hIdx idx).mpr ⟨label, hlabel, n, hn, hpair⟩
    exact ⟨idx, hidx, label, hnl, hpair⟩
  case unique =>
    rintro n _ idx₁ idx₂ ⟨_, l₁, hnl₁, hp₁⟩ ⟨_, l₂, hnl₂, hp₂⟩
    have hl : l₁ = l₂ := unique_edge tw.labelTowerFn hnl₁ hnl₂
    subst l₂
    exact I.unique hp₁ hp₂
  -- Compose `π ∘ pairTower` to obtain `N : ω → U_t`.
  obtain ⟨N, fN, eN⟩ := ZF.exists_compositionFunction Z I fpt fπ
  have hN_spec : ∀ n U, Rd_entry_d (M := M) n U N ↔
      ∃ label Xn g ν,
        M.mem n ω ∧
        Rd_entry_d (M := M) n label tw.labelTower ∧
        IsOrbitSlice_d d.X W n g ∧
        (∀ u, M.mem u Xn ↔ Fn0_d n d.X u) ∧
        Rd_entry_d (M := M) label ν d.G ∧
        Ed_push_d d.X Xn ν g U := by
    intro n U
    constructor
    · intro hnU
      obtain ⟨hn, idx, hnidx, hidxU⟩ := (eN n U).mp hnU
      obtain ⟨_, _, l₁, hnl₁, hp₁⟩ := (ept n idx).mp hnidx
      obtain ⟨_, _, l₂, _, n', _, Xn, g, ν, hp₂, hs, hXraw, he, hpush⟩ := (eπ idx U).mp hidxU
      obtain ⟨rfl, rfl⟩ := kpair_injective_l M hp₁ hp₂
      exact ⟨l₁, Xn, g, ν, hn, hnl₁, hs, hXraw, he, hpush⟩
    · rintro ⟨label, Xn, g, ν, hn, hnl, hs, hXraw, he, hpush⟩
      have hlabel : M.mem label ω := (tw.labelTowerFn.bound_l hnl).2
      obtain ⟨idx, hp⟩ := I.total label n
      have hidx : M.mem idx Idx := (hIdx idx).mpr ⟨label, hlabel, n, hn, hp⟩
      have hrow : OrbitPoolRow_d ω ω d.X W d.G idx U :=
        ⟨label, hlabel, n, hn, Xn, g, ν, hp, hs, hXraw, he, hpush⟩
      have hXfn : ∀ u, M.mem u Xn ↔ M.IsSetFunctionFromTo I u n d.X :=
        fun u => (hXraw u).trans ⟨fn0_function_l kp, fn0_of_function_l kp⟩
      have hXsub : M.MemberSubset Xn S := fun u hu =>
        (space u).mpr ⟨n, hn, (hXfn u).mp hu⟩
      have hU_P₂ : M.mem U P₂ := by
        apply (hP₂ U).mpr
        intro B hBU
        have hBX : M.MemberSubset B Xn := ((hpush B).mp hBU).1
        exact (hP₁ B).mpr fun z hz => hXsub z (hBX z hz)
      have hU : M.mem U U_t := (hU_t U).mpr ⟨hU_P₂, idx, hidx, hrow⟩
      have hnidx : M.PairMember I n idx pairTower :=
        (ept n idx).mpr ⟨hn, hidx, label, hnl, hp⟩
      have hidxU : M.PairMember I idx U π :=
        (eπ idx U).mpr ⟨hidx, hU, hrow⟩
      exact (eN n U).mpr ⟨hn, idx, hnidx, hidxU⟩
  -- Stepwise `Rq_project_at_d` along adjacent internal lengths `k, sk ∈ ω`.
  have step_rq : ∀ k sk νk νsk,
      M.mem k ω → M.mem sk ω → M.SuccessorOf sk k →
      Rd_entry_d (M := M) k νk N → Rd_entry_d (M := M) sk νsk N →
      Rq_project_at_d d.X k sk νk νsk := by
    intro k sk νk νsk hk hsk hsucc hνk hνsk
    obtain ⟨lk, Xk, gk, μk, _, hklk, hsk_slice, hXk_raw, hlkμ, hpush_k⟩ := (hN_spec k νk).mp hνk
    obtain ⟨lsk, Xsk, gsk, μsk, _, hsklsk, hsk_slice2, hXsk_raw, hlskμ, hpush_sk⟩ :=
      (hN_spec sk νsk).mp hνsk
    have hsucc_eq : ∀ z, M.mem z sk ↔ M.mem z k ∨ z = k := fun z =>
      (hsucc z).trans (or_congr_right ⟨Z.1.eq_of_same_members z k, fun h => h ▸ fun _ => Iff.rfl⟩)
    have hst : Step (M := M) d.Q x lk lsk :=
      tw.labelTower_step Z real hx hsk hsucc_eq hklk hsklsk
    have hlk_mem : M.mem lk ω := (tw.labelTowerFn.bound_l hklk).2
    have hlsk_mem : M.mem lsk ω := (tw.labelTowerFn.bound_l hsklsk).2
    let idx_k : NodeIndex (M := M) ω := ⟨lk, hlk_mem⟩
    let idx_sk : NodeIndex (M := M) ω := ⟨lsk, hlsk_mem⟩
    have hμk_eq : μk = d.measures idx_k := unique_edge d.measureGraph hlkμ (d.measureRows idx_k)
    have hμsk_eq : μsk = d.measures idx_sk :=
      unique_edge d.measureGraph hlskμ (d.measureRows idx_sk)
    subst μk; subst μsk
    have hproj : Projects (M := M) (d.measures idx_k) (d.measures idx_sk) d.p :=
      d.projects x hx idx_k idx_sk hst
    have hpush_p : Ed_push_d d.X d.X (d.measures idx_sk) d.p (d.measures idx_k) :=
      hproj.toEdPush Z (d.good idx_k).1 (d.good idx_sk).1 d.projection
    have hk_sub_sk : M.MemberSubset k sk := fun z hz => (hsucc z).mpr (.inl hz)
    have short_fn : M.IsFunctionSpace I Xk k d.X :=
      fun u => (hXk_raw u).trans ⟨fn0_function_l kp, fn0_of_function_l kp⟩
    have long_fn : M.IsFunctionSpace I Xsk sk d.X :=
      fun u => (hXsk_raw u).trans ⟨fn0_function_l kp, fn0_of_function_l kp⟩
    have short : Rq_words_d k d.X Xk := (rq_words_l Z).mpr short_fn
    have long : Rq_words_d sk d.X Xsk := (rq_words_l Z).mpr long_fn
    obtain ⟨t, ht, prefixLaw⟩ := rq_prefix_map_l Z hk_sub_sk short_fn long_fn
    obtain ⟨Xk', hXk'_raw, hgk_raw⟩ := hsk_slice.2
    have hXk'_eq : Xk' = Xk :=
      Z.1.eq_of_same_members Xk' Xk fun u => (hXk'_raw u).trans (hXk_raw u).symm
    subst Xk'
    obtain ⟨Xsk', hXsk'_raw, hgsk_raw⟩ := hsk_slice2.2
    have hXsk'_eq : Xsk' = Xsk :=
      Z.1.eq_of_same_members Xsk' Xsk fun u => (hXsk'_raw u).trans (hXsk_raw u).symm
    subst Xsk'
    have stepLaw : ∀ a s, Rd_entry_d a s gsk ↔
        M.mem a d.X ∧ ∃ y r,
          Rd_entry_d a y d.p ∧
          Rd_entry_d y r gk ∧
          OrbitSnoc_d kp k r a s :=
      hstep k sk gk gsk hk hsk hsucc hsk_slice.1 hsk_slice2.1
    obtain ⟨νk', push_k', max_k⟩ := ed_push_measure_l Z (d.good idx_k).1 hgk_raw
    have eq_k : νk = νk' :=
      Z.1.eq_of_same_members νk νk' fun B => (hpush_k B).trans (push_k' B).symm
    rw [eq_k]
    exact internal_orbit_measure_prefix_rq_project Z short long d.projection hgk_raw hgsk_raw ht
      prefixLaw stepLaw max_k.1 hpush_p push_k' hpush_sk
  -- Full coherence `Td_coherent_tower_d d.X N` by internal `ω`-induction on `m`.
  have coh : Td_coherent_tower_d d.X N := by
    intro n m U V hnU hmV hnm
    have hnω : M.mem n ω := ((fn0_of_function_l kp fN).bound_l hnU).1
    have hmω : M.mem m ω := ((fn0_of_function_l kp fN).bound_l hmV).1
    let P_coh : M.Domain → Prop := fun m' =>
      M.MemberSubset n m' →
        ∀ U' V', Rd_entry_d (M := M) n U' N → Rd_entry_d (M := M) m' V' N →
          ∃ X Y, (∀ a, M.mem a X ↔ Fn0_d n d.X a) ∧ (∀ a, M.mem a Y ↔ Fn0_d m' d.X a) ∧
            ∀ D, M.MemberSubset D X → ∃ E,
              (∀ y, M.mem y E ↔ M.mem y Y ∧ ∃ r, M.mem r D ∧ M.MemberSubset r y) ∧
              (M.mem D U' ↔ M.mem E V')
    have hcoh_m : P_coh m := by
      apply hw.induction P_coh _ _ _ m hmω
      · obtainₛ B, hB :=
          ⟪m' ∈ ω | n ⊆ m' → ∀ U' V', rd_entry0_sat_l(n, U', N) → rd_entry0_sat_l(m', V', N) →
            ∃ X Y, (∀ a, a ∈ X ↔ Fn0_d(n, d.X, a)) ∧ (∀ a, a ∈ Y ↔ Fn0_d(m', d.X, a)) ∧
              ∀ D, D ⊆ X → ∃ E, (∀ y, y ∈ E ↔ y ∈ Y ∧ ∃ r ∈ D, r ⊆ y) ∧ (D ∈ U' ↔ E ∈ V')⟫ using I
        exact ⟨B, hB⟩
      · intro o ho hn_sub_o U' V' hnU' hoV'
        have hno : n = o := Z.1.eq_of_same_members n o fun z =>
          ⟨fun hz => (ho z (hn_sub_o z hz)).elim, fun hz => (ho z hz).elim⟩
        subst hno
        have hUV : U' = V' := unique_edge (fn0_of_function_l kp fN) hnU' hoV'
        subst hUV
        obtain ⟨_, X, _, _, _, _, _, hX_raw, _, _⟩ := (hN_spec n U').mp hnU'
        refine ⟨X, X, hX_raw, hX_raw, ?_⟩
        intro D hDX
        refine ⟨D, ?_, Iff.rfl⟩
        intro y
        constructor
        · intro hy
          exact ⟨hDX y hy, y, hy, fun _ hz => hz⟩
        · rintro ⟨hyX, r, hrD, hry⟩
          have heq : r = y :=
            fn0_mem_subset_eq Z ((hX_raw r).mp (hDX r hrD)) ((hX_raw y).mp hyX) hry
          exact heq ▸ hrD
      · intro k hk ih sk hsucc hn_sub_sk U' V' hnU' hskV'
        obtain ⟨sk', hsucc', hsk'⟩ := hw.1.2 k hk
        have hsk : M.mem sk ω := (hsucc'.eq Z.1 hsucc) ▸ hsk'
        -- Either `n = sk` (base case) or `n ⊆ k` (inductive step + `step_rq`).
        by_cases hnsk : n = sk
        · subst hnsk
          have hUV : U' = V' := unique_edge (fn0_of_function_l kp fN) hnU' hskV'
          subst hUV
          obtain ⟨_, X, _, _, _, _, _, hX_raw, _, _⟩ := (hN_spec n U').mp hnU'
          refine ⟨X, X, hX_raw, hX_raw, ?_⟩
          intro D hDX
          refine ⟨D, ?_, Iff.rfl⟩
          intro y
          constructor
          · intro hy
            exact ⟨hDX y hy, y, hy, fun _ hz => hz⟩
          · rintro ⟨hyX, r, hrD, hry⟩
            have heq : r = y :=
              fn0_mem_subset_eq Z ((hX_raw r).mp (hDX r hrD)) ((hX_raw y).mp hyX) hry
            exact heq ▸ hrD
        · have hn_sub_k : M.MemberSubset n k := by
            intro z hz
            rcases (hsucc z).mp (hn_sub_sk z hz) with hzk | hzk
            · exact hzk
            · have hzk_eq : z = k := Z.1.eq_of_same_members z k hzk
              subst hzk_eq
              exfalso
              apply hnsk
              apply Z.1.eq_of_same_members n sk
              intro a
              constructor
              · exact hn_sub_sk a
              · intro ha
                rcases (hsucc a).mp ha with hak | hak
                · exact (hw.members_areOrdinals kp n hnω).transitive z hz a hak
                · have hak_eq : a = z := Z.1.eq_of_same_members a z hak
                  exact hak_eq ▸ hz
          obtain ⟨Vk, hkVk⟩ := (fN.2.1 k).mp hk
          obtain ⟨Xn, Xk, hXn, hXk, hih⟩ := ih hn_sub_k U' Vk hnU' hkVk
          obtain ⟨_, Xsk, _, _, _, _, _, hXsk, _, _⟩ := (hN_spec sk V').mp hskV'
          have hstep_rq : Rq_project_at_d d.X k sk Vk V' :=
            step_rq k sk Vk V' hk hsk hsucc hkVk hskV'
          obtain ⟨Xk', Xsk', hXk', hXsk', hstep_coh⟩ := coherent_step_of_rq_project Z hstep_rq
          have hXk_eq : Xk' = Xk :=
            Z.1.eq_of_same_members Xk' Xk fun u => (hXk' u).trans (hXk u).symm
          have hXsk_eq : Xsk' = Xsk :=
            Z.1.eq_of_same_members Xsk' Xsk fun u => (hXsk' u).trans (hXsk u).symm
          subst Xk'; subst Xsk'
          refine ⟨Xn, Xsk, hXn, hXsk, ?_⟩
          intro D hDXn
          obtain ⟨Ek, hEk, hDEk⟩ := hih D hDXn
          have hEk_sub : M.MemberSubset Ek Xk := fun y hy => ((hEk y).mp hy).1
          obtain ⟨Esk, hEsk, hEkEsk⟩ := hstep_coh Ek hEk_sub
          have hEsk_spec : ∀ y, M.mem y Esk ↔
              M.mem y Xsk ∧ ∃ r, M.mem r D ∧ M.MemberSubset r y := by
            intro y
            rw [hEsk y]
            constructor
            · rintro ⟨hy, r', hr'Ek, hr'y⟩
              obtain ⟨_, r, hrD, hrr'⟩ := (hEk r').mp hr'Ek
              exact ⟨hy, r, hrD, fun z hz => hr'y z (hrr' z hz)⟩
            · rintro ⟨hy, r, hrD, hry⟩
              have hk_sub_sk : M.MemberSubset k sk := fun z hz => (hsucc z).mpr (.inl hz)
              have fy := fn0_function_l kp ((hXsk y).mp hy)
              obtain ⟨r', hcut⟩ := ZF.exists_restriction Z I y k
              have fr' := hcut.isSetFunctionFromTo fy hk_sub_sk
              have hr'Xk : M.mem r' Xk := (hXk r').mpr (fn0_of_function_l kp fr')
              have hr'y : M.MemberSubset r' y := (ds_restrict_iff_l I fr' fy.1).mp hcut
              have hrr' : M.MemberSubset r r' := by
                intro p hp
                have f_r := fn0_function_l kp ((hXn r).mp (hDXn r hrD))
                obtain ⟨i, v, hip⟩ := f_r.1.1 p hp
                have hivr : M.PairMember I i v r := ⟨p, hip, hp⟩
                have hi : M.mem i n := (f_r.2.1 i).mpr ⟨v, hivr⟩
                have hivy : M.PairMember I i v y := ⟨p, hip, hry p hp⟩
                have hi_k : M.mem i k := hn_sub_k i hi
                obtain ⟨p', hp', hp'r'⟩ := (hcut.2 i v).mpr ⟨hi_k, hivy⟩
                have hpp' : p' = p := I.unique hp' hip
                exact hpp' ▸ hp'r'
              exact ⟨hy, r', (hEk r').mpr ⟨hr'Xk, r, hrD, hrr'⟩, hr'y⟩
          exact ⟨Esk, hEsk_spec, hDEk.trans hEkEsk⟩
    exact hcoh_m hnm U V hnU hmV
  -- Package `BoundedOrbitFamily` and `RQOrbitPoolData`.
  let OrbitSpec : M.Domain → M.Domain → M.Domain → M.Domain → M.Domain → Prop :=
    fun idx label n Xn g =>
      M.mem label ω ∧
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
  exact ⟨Idx, U_t, π, pairTower, N, fam, hIdx, rfl, rfl,
    fn0_of_function_l kp fπ, eπ, onto, fn0_of_function_l kp fpt, ept,
    fn0_of_function_l kp fN, hN_spec, step_rq, coh, pool⟩

/-- Main Focus Sprint construction: from an internal real tower `tw` over a
possibly nonstandard `ω`, construct the internal measure sequence `N : ω → U_t`
(`Fn0_d ω U_t N`) inside `M` whose value at every `n ∈ ω` is the pushforward
of `d.measures (L(x ↾ n))` along the length-`n` internal orbit map `g_n`,
together with:
- the exact `OrbitPoolRow_d` characterization of `π : Idx ↠ U_t`,
- stepwise `Rq_project_at_d d.X k sk ν_k ν_sk` for every `k, sk ∈ ω` with
  `M.SuccessorOf sk k`,
- full coherence `Td_coherent_tower_d d.X N`, and
- the packaged `RQOrbitPoolData` witness, and
- the recursion law for the same orbit slices used to form the measures. -/
theorem InternalRealTower.buildTdTower_with_orbit
    {ω R A κ x : M.Domain}
    (hw : M.IsOmega ω)
    (real : Baire_d I ω R)
    (d : RQNodeData (M := M) ω R A κ)
    (m : InternalLabelMaps (M := M) d)
    (hx : M.mem x R)
    (tw : InternalRealTower (M := M) d m x) :
    ∃ (S W Idx U_t π pairTower N : M.Domain)
      (fam : BoundedOrbitFamily (M := M) (ω := ω) (P := d.X) d),
      Fseq_space_d I ω d.X S ∧
      M.IsSequenceOfLength I W ω ∧
      M.IsCartesianProduct I Idx ω ω ∧
      fam.Idx = Idx ∧
      fam.H_words = S ∧
      Fn0_d (M := M) Idx U_t π ∧
      (∀ idx U, Rd_entry_d (M := M) idx U π ↔
        M.mem idx Idx ∧ M.mem U U_t ∧ OrbitPoolRow_d ω ω d.X W d.G idx U) ∧
      (∀ U, M.mem U U_t → ∃ idx, M.mem idx Idx ∧ M.PairMember I idx U π) ∧
      Fn0_d (M := M) ω Idx pairTower ∧
      (∀ n idx, Rd_entry_d (M := M) n idx pairTower ↔
        M.mem n ω ∧ M.mem idx Idx ∧ PairTowerRow_d tw.labelTower n idx) ∧
      Fn0_d (M := M) ω U_t N ∧
      (∀ n U, Rd_entry_d (M := M) n U N ↔
        ∃ label Xn g ν,
          M.mem n ω ∧
          Rd_entry_d (M := M) n label tw.labelTower ∧
          IsOrbitSlice_d d.X W n g ∧
          (∀ u, M.mem u Xn ↔ Fn0_d n d.X u) ∧
          Rd_entry_d (M := M) label ν d.G ∧
          Ed_push_d d.X Xn ν g U) ∧
      (∀ k sk νk νsk,
        M.mem k ω → M.mem sk ω → M.SuccessorOf sk k →
        Rd_entry_d (M := M) k νk N → Rd_entry_d (M := M) sk νsk N →
        Rq_project_at_d d.X k sk νk νsk) ∧
      Td_coherent_tower_d d.X N ∧
      RQOrbitPoolData (M := M) (ω := ω) (P := d.X) (U_t := U_t) d ∧
      (∀ n, M.mem n ω → ∃ g, IsOrbitSlice_d d.X W n g) ∧
      (∀ k sk gk gsk,
        M.mem k ω → M.mem sk ω → M.SuccessorOf sk k →
        IsOrbitSlice_d d.X W k gk → IsOrbitSlice_d d.X W sk gsk →
        ∀ a v, Rd_entry_d (M := M) a v gsk ↔
          M.mem a d.X ∧ ∃ y r,
            Rd_entry_d (M := M) a y d.p ∧
            Rd_entry_d (M := M) y r gk ∧
            OrbitSnoc_d (ZF.modelsKP Z) k r a v) := by
  obtain ⟨S, W, space, seq, slices, _, stepLaw⟩ :=
    internal_orbit_family_exists Z hw d.projection
  obtain ⟨Idx, U_t, π, pairTower, N, fam, idx, eqIdx, eqWords, fnπ, rows, onto,
    fnPair, pairRows, fnN, spec, step, coh, pool⟩ :=
    tw.buildTdTower_from_orbit Z hw real d m hx space seq slices stepLaw
  refine ⟨S, W, Idx, U_t, π, pairTower, N, fam, space, seq, idx, eqIdx, eqWords,
    fnπ, rows, onto, fnPair, pairRows, fnN, spec, step, coh, pool, slices, ?_⟩
  intro k sk gk gsk hk hsk succ slice succSlice
  exact stepLaw k sk gk gsk hk hsk succ slice.1 succSlice.1

/-- The original tower interface, omitting the orbit recursion witnesses. -/
theorem InternalRealTower.buildTdTower
    {ω R A κ x : M.Domain}
    (hw : M.IsOmega ω)
    (real : Baire_d I ω R)
    (d : RQNodeData (M := M) ω R A κ)
    (m : InternalLabelMaps (M := M) d)
    (hx : M.mem x R)
    (tw : InternalRealTower (M := M) d m x) :
    ∃ (S W Idx U_t π pairTower N : M.Domain)
      (fam : BoundedOrbitFamily (M := M) (ω := ω) (P := d.X) d),
      Fseq_space_d I ω d.X S ∧
      M.IsSequenceOfLength I W ω ∧
      M.IsCartesianProduct I Idx ω ω ∧
      fam.Idx = Idx ∧
      fam.H_words = S ∧
      Fn0_d (M := M) Idx U_t π ∧
      (∀ idx U, Rd_entry_d (M := M) idx U π ↔
        M.mem idx Idx ∧ M.mem U U_t ∧ OrbitPoolRow_d ω ω d.X W d.G idx U) ∧
      (∀ U, M.mem U U_t → ∃ idx, M.mem idx Idx ∧ M.PairMember I idx U π) ∧
      Fn0_d (M := M) ω Idx pairTower ∧
      (∀ n idx, Rd_entry_d (M := M) n idx pairTower ↔
        M.mem n ω ∧ M.mem idx Idx ∧ PairTowerRow_d tw.labelTower n idx) ∧
      Fn0_d (M := M) ω U_t N ∧
      (∀ n U, Rd_entry_d (M := M) n U N ↔
        ∃ label Xn g ν,
          M.mem n ω ∧
          Rd_entry_d (M := M) n label tw.labelTower ∧
          IsOrbitSlice_d d.X W n g ∧
          (∀ u, M.mem u Xn ↔ Fn0_d n d.X u) ∧
          Rd_entry_d (M := M) label ν d.G ∧
          Ed_push_d d.X Xn ν g U) ∧
      (∀ k sk νk νsk,
        M.mem k ω → M.mem sk ω → M.SuccessorOf sk k →
        Rd_entry_d (M := M) k νk N → Rd_entry_d (M := M) sk νsk N →
        Rq_project_at_d d.X k sk νk νsk) ∧
      Td_coherent_tower_d d.X N ∧
      RQOrbitPoolData (M := M) (ω := ω) (P := d.X) (U_t := U_t) d := by
  obtain ⟨S, W, Idx, U_t, π, pairTower, N, fam, space, seq, idx, eqIdx, eqWords, fnπ,
    rows, onto, fnPair, pairRows, fnN, spec, step, coh, pool, _, _⟩ :=
    tw.buildTdTower_with_orbit Z hw real d m hx
  exact ⟨S, W, Idx, U_t, π, pairTower, N, fam, space, seq, idx, eqIdx, eqWords, fnπ,
    rows, onto, fnPair, pairRows, fnN, spec, step, coh, pool⟩

/-- Corollary reducing `Td_measured_projection_d ω d.X Q D U_t x` directly to the
two remaining obligations:
1. measure-one section tests (`Td_section_test_d`), and
2. tower completeness (every tower-selection `E` has a branch `b : ω → d.X`). -/
theorem InternalRealTower.buildTdTower_toMeasuredProjection
    {ω R A κ x Q D : M.Domain}
    (hw : M.IsOmega ω)
    (real : Baire_d I ω R)
    (d : RQNodeData (M := M) ω R A κ)
    (m : InternalLabelMaps (M := M) d)
    (hx : M.mem x R)
    (tw : InternalRealTower (M := M) d m x)
    (h_rest : ∀ U_t N,
      Fn0_d (M := M) ω U_t N →
      Td_coherent_tower_d d.X N →
      (∀ n, M.mem n ω → ∃ E, Td_section_test_d ω d.X Q D x N n E) ∧
      (∀ C E, Fn0_d ω C E →
        (∀ n Q', Rd_entry_d n Q' E → ∃ U, Rd_entry_d n U N ∧ M.mem Q' U) →
        ∃ b, Fn0_d ω d.X b ∧ ∀ n Q', Rd_entry_d n Q' E →
          ∃ r, M.mem r Q' ∧ Fn0_d n d.X r ∧ M.MemberSubset r b)) :
    ∃ U_t,
      RQOrbitPoolData (M := M) (ω := ω) (P := d.X) (U_t := U_t) d ∧
      Td_measured_projection_d ω d.X Q D U_t x := by
  obtain ⟨_, _, _, U_t, _, _, N, _, _, _, _, _, _, _, _, _, _, _, hN, _, _, coh, pool⟩ :=
    tw.buildTdTower Z hw real d m hx
  obtain ⟨sections, complete⟩ := h_rest U_t N hN coh
  exact ⟨U_t, pool, N, hN, sections, coh, complete⟩

/-- Two pools indexed by the same orbit family consist of the same
pushforward measures, regardless of the real used to build the tower. -/
theorem orbit_pool_eq
    {w X W G Idx U V π ρ : M.Domain}
    (seq : M.IsSequenceOfLength I W w)
    {C : M.Domain} (measureGraph : Fn0_d (M := M) w C G)
    (fπ : Fn0_d (M := M) Idx U π) (fρ : Fn0_d (M := M) Idx V ρ)
    (rowsπ : ∀ idx μ, Rd_entry_d (M := M) idx μ π ↔
      M.mem idx Idx ∧ M.mem μ U ∧ OrbitPoolRow_d w w X W G idx μ)
    (rowsρ : ∀ idx μ, Rd_entry_d (M := M) idx μ ρ ↔
      M.mem idx Idx ∧ M.mem μ V ∧ OrbitPoolRow_d w w X W G idx μ)
    (ontoπ : ∀ μ, M.mem μ U → ∃ idx, M.mem idx Idx ∧ M.PairMember I idx μ π)
    (ontoρ : ∀ μ, M.mem μ V → ∃ idx, M.mem idx Idx ∧ M.PairMember I idx μ ρ) :
    U = V := by
  have unique {idx A B} (hA : OrbitPoolRow_d w w X W G idx A)
      (hB : OrbitPoolRow_d w w X W G idx B) : A = B := by
    obtain ⟨l,_,n,_,Xn,g,μ,pair,slice,words,edge,push⟩ := hA
    obtain ⟨l',_,n',_,Xn',g',μ',pair',slice',words',edge',push'⟩ := hB
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair pair'
    have eqX := Z.1.eq_of_same_members Xn Xn' fun a => (words a).trans (words' a).symm
    have eqg := seq.2.1.2 n g g' slice.1 slice'.1
    have eqμ := unique_edge measureGraph edge edge'
    subst Xn' g' μ'
    exact Z.1.eq_of_same_members A B fun a => (push a).trans (push' a).symm
  apply Z.1.eq_of_same_members
  intro μ
  constructor
  · intro hμ
    obtain ⟨idx,hi,h⟩ := ontoπ μ hμ
    obtain ⟨ν,hν,edge⟩ := fρ.2.1 idx hi
    have eq := unique ((rowsπ idx μ).mp h).2.2 ((rowsρ idx ν).mp edge).2.2
    exact eq.symm ▸ hν
  · intro hμ
    obtain ⟨idx,hi,h⟩ := ontoρ μ hμ
    obtain ⟨ν,hν,edge⟩ := fπ.2.1 idx hi
    have eq := unique ((rowsρ idx μ).mp h).2.2 ((rowsπ idx ν).mp edge).2.2
    exact eq.symm ▸ hν

#print axioms orbit_pool_eq
#print axioms InternalRealTower.buildTdTower_from_orbit

end Build

end UltimateL.Sealing.Measure
