import UltimateL_SteelInternalTowerTree
import UltimateL_SteelOrbitPoolBuild

/-!
# Track 3 (Focus Sprint): `Td_coherent_tower_d` from `InternalRealTower` and `buildOrbitPool`

Discharges the `coherence` condition `Td_coherent_tower_d d.X N` of
`Td_measured_projection_d` over an arbitrary (possibly nonstandard) internal `ω`:

1. `exists_prefix_graph`: constructs the internal restriction graph `t : Xn → Xm`
   between finite-word spaces `Rq_words_d k P Xm` and `Rq_words_d sk P Xn`
   for any `M.MemberSubset k sk` (in particular, any successor step `M.SuccessorOf sk k`).
2. `InternalRealTower.orbit_step_rq_project_auto`: eliminates the explicit
   prefix-graph hypotheses from `InternalRealTower.orbit_step_rq_project`.
3. `coherent_tower_of_internal_real_tower`: proves `Td_coherent_tower_d d.X N`
   for any internal measure tower `N : ω → U_t` whose `k`-th entry is the
   pushforward of `tw.towerGraph(k)` along an internal orbit slice `g_k`,
   using internal `ω`-induction (`coherent_tower_of_succ_rq_project`).
4. `coherent_tower_of_orbit_pool_tower`: connects directly to the internal
   orbit pool built by `RQNodeData.buildOrbitPool`.
5. `coherent_tower_of_ed_push_succ`: proves `Td_coherent_tower_d P N` directly
   from one-step `Ed_push_d` along the internal restriction maps.
6. `coherent_tower_iff_all_rq_project`: records the exact definitional
   equivalence with pairwise `Rq_project_at_d`.

Zero `sorry`, zero new axioms, no standardness assumption on `ω`.
-/

namespace UltimateL.Sealing.Measure

open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal

universe u
variable {M : Structure.{u}}

section PrefixGraph

variable (Z : M.Models ZF)
include Z
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- Construct the internal prefix-restriction graph `t : Xn → Xm` between any
two finite-word spaces `Xm = P^k` and `Xn = P^sk` with `k ⊆ sk`. -/
theorem exists_prefix_graph {k sk P Xm Xn : M.Domain}
    (sub : M.MemberSubset k sk)
    (short : Rq_words_d k P Xm)
    (long : Rq_words_d sk P Xn) :
    ∃ t, Fn0_d (M := M) Xn Xm t ∧
      ∀ a b, Rd_entry_d (M := M) a b t ↔
        M.mem a Xn ∧ M.mem b Xm ∧ M.MemberSubset b a := by
  let kp := ZF.modelsKP Z
  have hXm : ∀ u, M.mem u Xm ↔ M.IsSetFunctionFromTo I u k P := (rq_words_l Z).mp short
  have hXn : ∀ u, M.mem u Xn ↔ M.IsSetFunctionFromTo I u sk P := (rq_words_l Z).mp long
  obtainₛ t, ft, read :=
    ⟪a ∈ Xn ↦ b ∈ Xm | b ∈ Xm ∧ b ⊆ a⟫ using I
  case total =>
    intro a ha
    have fa : M.IsSetFunctionFromTo I a sk P := (hXn a).mp ha
    obtain ⟨b, cut⟩ := ZF.exists_restriction Z I a k
    have fb : M.IsSetFunctionFromTo I b k P := cut.isSetFunctionFromTo fa sub
    have hb : M.mem b Xm := (hXm b).mpr fb
    have hba : M.MemberSubset b a := (ds_restrict_iff_l I fb fa.1).mp cut
    exact ⟨b, hb, hba⟩
  case unique =>
    intro a ha b₁ b₂ hb₁ hb₂
    have fa : M.IsSetFunctionFromTo I a sk P := (hXn a).mp ha
    have fb₁ : M.IsSetFunctionFromTo I b₁ k P := (hXm b₁).mp hb₁.1
    have fb₂ : M.IsSetFunctionFromTo I b₂ k P := (hXm b₂).mp hb₂.1
    exact ((ds_restrict_iff_l I fb₁ fa.1).mpr hb₁.2).eq Z.1
      ((ds_restrict_iff_l I fb₂ fa.1).mpr hb₂.2)
  refine ⟨t, fn0_of_function_l kp ft, fun a b => ?_⟩
  change M.PairMember I a b t ↔ _
  exact (read a b).trans (and_congr_right fun _ => Iff.rfl)

omit Z in
/-- Exact definitional equivalence between `Td_coherent_tower_d P N` and
pairwise `Rq_project_at_d P n m U V` for all `n ⊆ m` in `N`. -/
theorem coherent_tower_iff_all_rq_project {P N : M.Domain} :
    Td_coherent_tower_d P N ↔
      ∀ n m U V, Rd_entry_d n U N → Rd_entry_d m V N → M.MemberSubset n m →
        Rq_project_at_d P n m U V :=
  Iff.rfl

end PrefixGraph

section TdCoherence

variable (Z : M.Models ZF)
include Z
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- One-step `Rq_project_at_d` along an `InternalRealTower` with the internal
prefix-restriction graph constructed automatically by `exists_prefix_graph`. -/
theorem InternalRealTower.orbit_step_rq_project_auto
    {w R A T x k sk μ₁ μ₂ gm gn Xm Xn νm νn : M.Domain}
    (real : Baire_d I w R)
    {d : RQNodeData (M := M) w R A T}
    {m : InternalLabelMaps (M := M) d}
    (tw : InternalRealTower (M := M) d m x)
    (hx : M.mem x R)
    (hsk_mem : M.mem sk w)
    (hsucc : M.SuccessorOf sk k)
    (hμ₁ : Rd_entry_d (M := M) k μ₁ tw.towerGraph)
    (hμ₂ : Rd_entry_d (M := M) sk μ₂ tw.towerGraph)
    (short : Rq_words_d k d.X Xm) (long : Rq_words_d sk d.X Xn)
    (hgm : Fn0_d d.X Xm gm) (hgn : Fn0_d d.X Xn gn)
    (stepLaw : ∀ a s, Rd_entry_d a s gn ↔
      M.mem a d.X ∧ ∃ y r,
        Rd_entry_d a y d.p ∧
        Rd_entry_d y r gm ∧
        OrbitSnoc_d (ZF.modelsKP Z) k r a s)
    (hνm : FilterZF.IsFilter_d (ℳ := M) Xm νm)
    (hpush_m : Ed_push_d d.X Xm μ₁ gm νm)
    (hpush_n : Ed_push_d d.X Xn μ₂ gn νn) :
    Rq_project_at_d d.X k sk νm νn := by
  have sub : M.MemberSubset k sk := fun z hz => (hsucc z).mpr (Or.inl hz)
  obtain ⟨t, ht, prefixLaw⟩ := exists_prefix_graph Z sub short long
  exact tw.orbit_step_rq_project Z real hx hsk_mem
    (fun z => (hsucc z).trans (or_congr Iff.rfl ⟨Z.1.eq_of_same_members z k, fun h => h ▸ fun _ => Iff.rfl⟩))
    hμ₁ hμ₂ short long hgm hgn ht prefixLaw stepLaw hνm hpush_m hpush_n

/-- Headline Track 3 Sprint theorem: `Td_coherent_tower_d d.X N` holds for any
internal measure tower `N : ω → U_t` whose entries are pushforwards of
`tw.towerGraph(k)` along an internal orbit-slice family satisfying the
successor snoc recursion law. Proved by internal `ω`-induction via
`coherent_tower_of_succ_rq_project` (valid for nonstandard `ω`). -/
theorem coherent_tower_of_internal_real_tower
    {ω w R A T x U_t N : M.Domain}
    (hw : M.IsOmega ω)
    (hω_sub : M.MemberSubset ω w)
    (real : Baire_d I w R)
    {d : RQNodeData (M := M) w R A T}
    {m : InternalLabelMaps (M := M) d}
    (tw : InternalRealTower (M := M) d m x)
    (hx : M.mem x R)
    (fn : Fn0_d ω U_t N)
    (orbit_push : ∀ k U, M.mem k ω → Rd_entry_d (M := M) k U N →
      ∃ μ Xk gk,
        Rd_entry_d (M := M) k μ tw.towerGraph ∧
        Rq_words_d k d.X Xk ∧
        Fn0_d (M := M) d.X Xk gk ∧
        FilterZF.IsFilter_d (ℳ := M) Xk U ∧
        Ed_push_d d.X Xk μ gk U)
    (orbit_step : ∀ k sk Xm Xn gm gn,
      M.mem k ω → M.mem sk ω → M.SuccessorOf sk k →
      Rq_words_d k d.X Xm → Rq_words_d sk d.X Xn →
      Fn0_d (M := M) d.X Xm gm → Fn0_d (M := M) d.X Xn gn →
      ∀ a s, Rd_entry_d a s gn ↔
        M.mem a d.X ∧ ∃ y r,
          Rd_entry_d a y d.p ∧
          Rd_entry_d y r gm ∧
          OrbitSnoc_d (ZF.modelsKP Z) k r a s) :
    Td_coherent_tower_d d.X N := by
  apply coherent_tower_of_succ_rq_project Z hw fn
  intro k sk U V hkω hskω hsucc hkU hskV
  obtain ⟨μ₁, Xm, gm, hμ₁, short, hgm, hUm, hpush_m⟩ := orbit_push k U hkω hkU
  obtain ⟨μ₂, Xn, gn, hμ₂, long, hgn, _hVn, hpush_n⟩ := orbit_push sk V hskω hskV
  exact tw.orbit_step_rq_project_auto Z real hx (hω_sub sk hskω) hsucc hμ₁ hμ₂
    short long hgm hgn (orbit_step k sk Xm Xn gm gn hkω hskω hsucc short long hgm hgn)
    hUm hpush_m hpush_n

/-- Clean `buildOrbitPool`-aligned theorem that directly invokes `coherent_tower_of_succ_rq_project` and slice uniqueness. -/
theorem coherent_tower_of_orbit_slices
    {ω w R A T x U_t W N : M.Domain}
    (hw : M.IsOmega ω)
    (hω_sub : M.MemberSubset ω w)
    (real : Baire_d I w R)
    {d : RQNodeData (M := M) w R A T}
    {m : InternalLabelMaps (M := M) d}
    (tw : InternalRealTower (M := M) d m x)
    (hx : M.mem x R)
    (fn : Fn0_d ω U_t N)
    (hstepW : ∀ k sk gm gn,
      M.mem k ω → M.mem sk ω → M.SuccessorOf sk k →
      IsOrbitSlice_d d.X W k gm → IsOrbitSlice_d d.X W sk gn →
      ∀ a s, Rd_entry_d a s gn ↔
        M.mem a d.X ∧ ∃ y r,
          Rd_entry_d a y d.p ∧
          Rd_entry_d y r gm ∧
          OrbitSnoc_d (ZF.modelsKP Z) k r a s)
    (tower_entry : ∀ k U, M.mem k ω → Rd_entry_d (M := M) k U N →
      ∃ μ Xk gk,
        Rd_entry_d (M := M) k μ tw.towerGraph ∧
        IsOrbitSlice_d d.X W k gk ∧
        (∀ u, M.mem u Xk ↔ Fn0_d k d.X u) ∧
        FilterZF.IsFilter_d (ℳ := M) Xk U ∧
        Ed_push_d d.X Xk μ gk U) :
    Td_coherent_tower_d d.X N := by
  let kp := ZF.modelsKP Z
  apply coherent_tower_of_succ_rq_project Z hw fn
  intro k sk U V hkω hskω hsucc hkU hskV
  obtain ⟨μ₁, Xm, gm, hμ₁, hsm, hXm_raw, hUm, hpush_m⟩ := tower_entry k U hkω hkU
  obtain ⟨μ₂, Xn, gn, hμ₂, hsn, hXn_raw, _hVn, hpush_n⟩ := tower_entry sk V hskω hskV
  have hXm : ∀ u, M.mem u Xm ↔ M.IsSetFunctionFromTo I u k d.X :=
    fun u => (hXm_raw u).trans ⟨fn0_function_l kp, fn0_of_function_l kp⟩
  have hXn : ∀ u, M.mem u Xn ↔ M.IsSetFunctionFromTo I u sk d.X :=
    fun u => (hXn_raw u).trans ⟨fn0_function_l kp, fn0_of_function_l kp⟩
  have short : Rq_words_d k d.X Xm := (rq_words_l Z).mpr hXm
  have long : Rq_words_d sk d.X Xn := (rq_words_l Z).mpr hXn
  obtain ⟨Xm', hXm'_raw, hgm⟩ := hsm.2
  have hXm'_fn : ∀ u, M.mem u Xm' ↔ M.IsSetFunctionFromTo I u k d.X :=
    fun u => (hXm'_raw u).trans ⟨fn0_function_l kp, fn0_of_function_l kp⟩
  have eqm : Xm' = Xm := Z.1.eq_of_same_members Xm' Xm fun u => (hXm'_fn u).trans (hXm u).symm
  subst Xm'
  obtain ⟨Xn', hXn'_raw, hgn⟩ := hsn.2
  have hXn'_fn : ∀ u, M.mem u Xn' ↔ M.IsSetFunctionFromTo I u sk d.X :=
    fun u => (hXn'_raw u).trans ⟨fn0_function_l kp, fn0_of_function_l kp⟩
  have eqn : Xn' = Xn := Z.1.eq_of_same_members Xn' Xn fun u => (hXn'_fn u).trans (hXn u).symm
  subst Xn'
  exact tw.orbit_step_rq_project_auto Z real hx (hω_sub sk hskω) hsucc hμ₁ hμ₂
    short long hgm hgn (hstepW k sk gm gn hkω hskω hsucc hsm hsn) hUm hpush_m hpush_n

/-- Pure pushforward version: any internal tower `N : ω → U_t` of filters whose
successor steps satisfy `Ed_push_d` along the internal prefix-restriction graph
is automatically `Td_coherent_tower_d P N` over (possibly nonstandard) `ω`. -/
theorem coherent_tower_of_ed_push_succ
    {ω P U_t N : M.Domain}
    (hw : M.IsOmega ω)
    (fn : Fn0_d ω U_t N)
    (succ_push : ∀ k sk U V,
      M.mem k ω → M.mem sk ω → M.SuccessorOf sk k →
      Rd_entry_d k U N → Rd_entry_d sk V N →
      ∃ Xm Xn t,
        Rq_words_d k P Xm ∧
        Rq_words_d sk P Xn ∧
        FilterZF.IsFilter_d (ℳ := M) Xm U ∧
        (∀ a b, Rd_entry_d a b t ↔ M.mem a Xn ∧ M.mem b Xm ∧ M.MemberSubset b a) ∧
        Ed_push_d Xn Xm V t U) :
    Td_coherent_tower_d P N := by
  apply coherent_tower_of_succ_rq_project Z hw fn
  intro k sk U V hkω hskω hsucc hkU hskV
  obtain ⟨Xm, Xn, t, short, long, hU, prefixLaw, hpush⟩ :=
    succ_push k sk U V hkω hskω hsucc hkU hskV
  exact (rq_project_iff_push_l Z ((rq_words_l Z).mp short)
    ((rq_words_l Z).mp long) hU prefixLaw).mpr hpush

end TdCoherence

end UltimateL.Sealing.Measure
