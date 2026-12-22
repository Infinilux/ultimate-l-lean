import UltimateL_TdTowerBuild
import UltimateL_TdSections
import UltimateL_TdMeasuredAssemble

/-!
# Base-hit reduction for `Td_measured_projection_d.sections` from `buildTdTower`

Connects the concrete internal measure tower `N : ω → U_t` produced by
`InternalRealTower.buildTdTower` (`UltimateL_TdTowerBuild.lean`) with the
`sections` reduction in `UltimateL_TdSections.lean` and the bundle assembly
in `UltimateL_TdMeasuredAssemble.lean`.

What is proved unconditionally inside `ZF` (zero `sorry`, zero new axioms,
no standardness assumption on `ω`):

1. `base_tag_preimage_exists`: Separation defines the exact base preimage
   `R_hit ⊆ d.X` of the `D`-tagged words zipped with `s = x ↾ n` along any
   internal orbit map `g : d.X → Xn`.
2. `td_tag_section_mem_iff_base_preimage`: exact biconditional
   `M.mem E U ↔ M.mem R_hit ν` under `Ed_push_d d.X Xn ν g U`.
   This proves that `M.mem R_hit ν` is not merely sufficient, it is
   **necessary and sufficient** (strictly irreducible without linking `D` to
   `d.measures`).
3. `InternalRealTower.buildTdTower_sections_of_tag_hit`: given `tw.buildTdTower`,
   eliminates all existential tower/slice/word-space/pushforward obligations
   in `InternalRealTower.sections_of_base_measure_one`, leaving only the
   single base measure-one hit hypothesis `∀ n s g Xn ν, ... → M.mem R_hit ν`.
4. `InternalRealTower.buildTdTower_toBundle_of_tag_hit` and
   `InternalRealTower.buildTdTower_toMeasuredProjection_of_tag_hit`: directly
   assemble `RQOrbitPoolData`, `InternalRealTower.MeasuredBundle`, and
   `Td_measured_projection_d ω d.X Q D U_t x`.
-/

namespace UltimateL.Sealing.Measure

open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal

universe u
variable {M : Structure.{u}}

section BasePreimage

variable (Z : M.Models ZF)
include Z
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- Separation existence of the canonical base preimage `R_hit ⊆ Y` of the
`D`-tagged words zipped with `s` along `g : Y → Xn`. -/
theorem base_tag_preimage_exists {n Q Y D s g : M.Domain} :
    ∃ R_hit, ∀ a, M.mem a R_hit ↔
      M.mem a Y ∧ ∀ v, Rd_entry_d a v g →
        ∃ q, M.mem q D ∧ Fn0_d n Q q ∧ Td_zip_d s v q := by
  obtainₛ R_hit, hR :=
    ⟪a ∈ Y | ∀ v, rd_entry0_sat_l(a, v, g) →
      ∃ q ∈ D, Fn0_d(n, Q, q) ∧ Td_zip_d(s, v, q)⟫
  exact ⟨R_hit, hR⟩

/-- Exact necessity-and-sufficiency characterization: under
`Ed_push_d Y Xn ν g U`, the tag section `E` (`Td_tag_section_d n Q Xn D s E`)
has `U`-measure one **if and only if** its canonical base preimage `R_hit`
has `ν`-measure one. -/
theorem td_tag_section_mem_iff_base_preimage
    {n Q Y Xn D s ν g U E R_hit : M.Domain}
    (hν : FilterZF.IsFilter_d (ℳ := M) Y ν)
    (hg : Fn0_d Y Xn g)
    (push : Ed_push_d Y Xn ν g U)
    (hE : Td_tag_section_d n Q Xn D s E)
    (hR : ∀ a, M.mem a R_hit ↔
      M.mem a Y ∧ ∀ v, Rd_entry_d a v g →
        ∃ q, M.mem q D ∧ Fn0_d n Q q ∧ Td_zip_d s v q) :
    M.mem E U ↔ M.mem R_hit ν := by
  rw [td_tag_section_mem_iff_of_ed_push Z hν hg push hE]
  constructor
  · rintro ⟨R, hRν, hhit⟩
    have hsub : M.MemberSubset R R_hit := fun a haR =>
      (hR a).mpr ⟨hν.1 R hRν a haR, hhit a haR⟩
    have hRhitY : M.MemberSubset R_hit Y := fun a ha => ((hR a).mp ha).1
    exact hν.2.2.1 R R_hit hRν hsub hRhitY
  · intro hRhitν
    exact ⟨R_hit, hRhitν, fun a ha => ((hR a).mp ha).2⟩

/-- Pointwise section witness directly from `M.mem R_hit ν` at a single
internal dimension `n ∈ ω`. -/
theorem td_section_test_of_base_preimage
    {ω P Q D x N n U Y Xn s ν g R_hit : M.Domain}
    (hnU : Rd_entry_d n U N)
    (hXn : Rq_words_d n P Xn)
    (hs_fn : Fn0_d n ω s)
    (hs_sub : M.MemberSubset s x)
    (hν : FilterZF.IsFilter_d (ℳ := M) Y ν)
    (hg : Fn0_d Y Xn g)
    (push : Ed_push_d Y Xn ν g U)
    (hR : ∀ a, M.mem a R_hit ↔
      M.mem a Y ∧ ∀ v, Rd_entry_d a v g →
        ∃ q, M.mem q D ∧ Fn0_d n Q q ∧ Td_zip_d s v q)
    (hRν : M.mem R_hit ν) :
    ∃ E, Td_section_test_d ω P Q D x N n E := by
  obtain ⟨E, hE⟩ := td_tag_section_exists Z (n := n) (Q := Q) (X := Xn) (D := D) (s := s)
  have hEU : M.mem E U :=
    (td_tag_section_mem_iff_base_preimage Z hν hg push hE hR).mpr hRν
  exact ⟨E, U, Xn, s, hnU, hEU, hXn, hs_fn, hs_sub, hE⟩

/-- Fiber-product style sufficient condition: any `ν`-measure-one set `R`
whose `g`-images land in the `D`-tagged zipped words directly implies
`M.mem R_hit ν` and hence `∃ E, Td_section_test_d ω P Q D x N n E`. -/
theorem td_section_test_of_fiber_hit
    {ω P Q D x N n U Y Xn s ν g R : M.Domain}
    (hnU : Rd_entry_d n U N)
    (hXn : Rq_words_d n P Xn)
    (hs_fn : Fn0_d n ω s)
    (hs_sub : M.MemberSubset s x)
    (hν : FilterZF.IsFilter_d (ℳ := M) Y ν)
    (hg : Fn0_d Y Xn g)
    (push : Ed_push_d Y Xn ν g U)
    (hRν : M.mem R ν)
    (hzip : ∀ a, M.mem a R →
      ∀ v, Rd_entry_d a v g →
        ∃ q, M.mem q D ∧ Fn0_d n Q q ∧ Td_zip_d s v q) :
    ∃ E, Td_section_test_d ω P Q D x N n E := by
  obtain ⟨R_hit, hR⟩ := base_tag_preimage_exists Z (n := n) (Q := Q) (Y := Y) (D := D) (s := s) (g := g)
  have hsub : M.MemberSubset R R_hit := fun a haR =>
    (hR a).mpr ⟨hν.1 R hRν a haR, hzip a haR⟩
  have hRhitY : M.MemberSubset R_hit Y := fun a ha => ((hR a).mp ha).1
  have hRhitν : M.mem R_hit ν := hν.2.2.1 R R_hit hRν hsub hRhitY
  exact td_section_test_of_base_preimage Z hnU hXn hs_fn hs_sub hν hg push hR hRhitν

end BasePreimage

section BuildTowerBaseHit

variable (Z : M.Models ZF)
include Z
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- Discharge `InternalRealTower.sections_of_base_measure_one` directly from
`tw.buildTdTower`: every slice, word-space, label, and pushforward witness is
supplied automatically by `hN_spec`, reducing the entire `sections` condition
to the strictly minimal base-measure tag-hit hypothesis. -/
theorem InternalRealTower.sections_of_buildTdTower_tag_hit
    {ω R A κ x Q D W U_t N : M.Domain}
    {d : RQNodeData (M := M) ω R A κ}
    {m : InternalLabelMaps (M := M) d}
    (tw : InternalRealTower (M := M) d m x)
    (hN : Fn0_d (M := M) ω U_t N)
    (hN_spec : ∀ n U, Rd_entry_d (M := M) n U N ↔
      ∃ label Xn g ν,
        M.mem n ω ∧
        Rd_entry_d (M := M) n label tw.labelTower ∧
        IsOrbitSlice_d d.X W n g ∧
        (∀ u, M.mem u Xn ↔ Fn0_d n d.X u) ∧
        Rd_entry_d (M := M) label ν d.G ∧
        Ed_push_d d.X Xn ν g U)
    (tag_hit : ∀ n s g Xn ν,
      M.mem n ω →
      Rd_entry_d n s tw.prefixGraph →
      IsOrbitSlice_d d.X W n g →
      Rq_words_d n d.X Xn →
      Rd_entry_d n ν tw.towerGraph →
      ∃ R_hit, M.mem R_hit ν ∧
        ∀ a, M.mem a R_hit →
          ∀ v, Rd_entry_d a v g →
            ∃ q, M.mem q D ∧ Fn0_d n Q q ∧ Td_zip_d s v q) :
    ∀ n, M.mem n ω → ∃ E, Td_section_test_d ω d.X Q D x N n E := by
  refine tw.sections_of_base_measure_one Z hN ?_
  intro n s μ hnω hs hμ
  obtain ⟨U, _hU, hnU⟩ := hN.2.1 n hnω
  obtain ⟨label, Xn, g, ν, _, hnl, hslice, hXn, hν_edge, hpush⟩ := (hN_spec n U).mp hnU
  obtain ⟨s', hs', hsl⟩ := (tw.labelTower_spec n label).mp hnl
  have hseq : s' = s := unique_edge tw.prefixFn hs' hs
  subst s'
  obtain ⟨s'', hs'', hs''μ⟩ := (tw.tower_spec n μ).mp hμ
  have hseq2 : s'' = s := unique_edge tw.prefixFn hs'' hs
  subst s''
  obtain ⟨label', hsl', hl'μ⟩ := (m.measureMap_spec s μ).mp hs''μ
  have hleq : label' = label := unique_edge m.labelFn hsl' hsl
  subst label'
  have hνeq : ν = μ := unique_edge d.measureGraph hν_edge hl'μ
  subst ν
  obtain ⟨Xn', hXn', hgn'⟩ := hslice.2
  have hXeq : Xn' = Xn := Z.1.eq_of_same_members Xn' Xn fun u => (hXn' u).trans (hXn u).symm
  subst Xn'
  obtain ⟨R_hit, hRμ, hhit⟩ := tag_hit n s g Xn μ hnω hs hslice hXn hμ
  exact ⟨U, Xn, g, R_hit, hnU, hXn, hgn', hpush, hRμ, hhit⟩

/-- Sharp `iff`-form: under the `buildTdTower` specification `hN_spec`, the
`sections` condition holds **if and only if** the canonical base preimage
`R_hit` of the `D`-tagged zipped words along `g_n` has measure one in
`tw.towerGraph(n)` for every internal `n ∈ ω`. -/
theorem InternalRealTower.sections_iff_buildTdTower_base_preimage
    {ω R A κ x Q D W U_t N : M.Domain}
    {d : RQNodeData (M := M) ω R A κ}
    {m : InternalLabelMaps (M := M) d}
    (tw : InternalRealTower (M := M) d m x)
    (hW_seq : M.IsSequenceOfLength I W ω)
    (hN : Fn0_d (M := M) ω U_t N)
    (hN_spec : ∀ n U, Rd_entry_d (M := M) n U N ↔
      ∃ label Xn g ν,
        M.mem n ω ∧
        Rd_entry_d (M := M) n label tw.labelTower ∧
        IsOrbitSlice_d d.X W n g ∧
        (∀ u, M.mem u Xn ↔ Fn0_d n d.X u) ∧
        Rd_entry_d (M := M) label ν d.G ∧
        Ed_push_d d.X Xn ν g U) :
    (∀ n, M.mem n ω → ∃ E, Td_section_test_d ω d.X Q D x N n E) ↔
      ∀ n s g Xn μ,
        M.mem n ω →
        Rd_entry_d n s tw.prefixGraph →
        IsOrbitSlice_d d.X W n g →
        Rq_words_d n d.X Xn →
        Rd_entry_d n μ tw.towerGraph →
        ∃ R_hit,
          (∀ a, M.mem a R_hit ↔
            M.mem a d.X ∧ ∀ v, Rd_entry_d a v g →
              ∃ q, M.mem q D ∧ Fn0_d n Q q ∧ Td_zip_d s v q) ∧
          M.mem R_hit μ := by
  constructor
  · intro hsec n s g Xn μ hnω hs hslice hXn hμ
    obtain ⟨E, U, Xn', s', hnU, hEU, hXn', hs'_fn, hs'_sub, hE⟩ := hsec n hnω
    have hns' : Rd_entry_d n s' tw.prefixGraph := (tw.prefix_spec n s').mpr ⟨hnω, hs'_fn, hs'_sub⟩
    have hseq : s' = s := unique_edge tw.prefixFn hns' hs
    subst s'
    obtain ⟨label, Xn'', g', ν, _, hnl, hslice', hXn'', hν_edge, hpush⟩ := (hN_spec n U).mp hnU
    have hgeq : g' = g := hW_seq.2.1.2 n g' g hslice'.1 hslice.1
    subst g'
    obtain ⟨Xn0, hXn0, hgn0⟩ := hslice.2
    have hX0 : Xn0 = Xn := Z.1.eq_of_same_members Xn0 Xn fun u => (hXn0 u).trans (hXn u).symm
    subst Xn0
    have hXeq1 : Xn' = Xn := Z.1.eq_of_same_members Xn' Xn fun u => (hXn' u).trans (hXn u).symm
    subst Xn'
    have hXeq2 : Xn'' = Xn := Z.1.eq_of_same_members Xn'' Xn fun u => (hXn'' u).trans (hXn u).symm
    subst Xn''
    obtain ⟨s0, hs0, hsl⟩ := (tw.labelTower_spec n label).mp hnl
    have hseq0 : s0 = s := unique_edge tw.prefixFn hs0 hs
    subst s0
    obtain ⟨s1, hs1, hs1μ⟩ := (tw.tower_spec n μ).mp hμ
    have hseq1 : s1 = s := unique_edge tw.prefixFn hs1 hs
    subst s1
    obtain ⟨label1, hsl1, hl1μ⟩ := (m.measureMap_spec s μ).mp hs1μ
    have hleq : label1 = label := unique_edge m.labelFn hsl1 hsl
    subst label1
    have hνeq : ν = μ := unique_edge d.measureGraph hν_edge hl1μ
    subst ν
    let idx : NodeIndex (M := M) ω := ⟨label, (m.labelFn.bound_l hsl).2⟩
    have hμeq : μ = d.measures idx := m.measure_eq_chosen idx hsl hs1μ
    obtain ⟨R_hit, hR⟩ :=
      base_tag_preimage_exists Z (n := n) (Q := Q) (Y := d.X) (D := D) (s := s) (g := g)
    have hνf : FilterZF.IsFilter_d (ℳ := M) d.X μ := hμeq ▸ (d.good idx).1.1
    exact ⟨R_hit, hR, (td_tag_section_mem_iff_base_preimage Z hνf hgn0 hpush hE hR).mp hEU⟩
  · intro hbase
    refine tw.sections_of_buildTdTower_tag_hit Z hN hN_spec ?_
    intro n s g Xn μ hnω hs hslice hXn hμ
    obtain ⟨R_hit, hR, hRμ⟩ := hbase n s g Xn μ hnω hs hslice hXn hμ
    exact ⟨R_hit, hRμ, fun a ha => ((hR a).mp ha).2⟩

/-- Assemble `RQOrbitPoolData` and `Td_measured_projection_d` directly from
`tw.buildTdTower`, the base tag-hit hypothesis, and tower completeness. -/
theorem InternalRealTower.buildTdTower_toMeasuredProjection_of_tag_hit
    {ω R A κ x Q D : M.Domain}
    (hw : M.IsOmega ω)
    (real : Baire_d I ω R)
    (d : RQNodeData (M := M) ω R A κ)
    (m : InternalLabelMaps (M := M) d)
    (hx : M.mem x R)
    (tw : InternalRealTower (M := M) d m x)
    (h_tag : ∀ W U_t N,
      Fn0_d (M := M) ω U_t N →
      (∀ n U, Rd_entry_d (M := M) n U N ↔
        ∃ label Xn g ν,
          M.mem n ω ∧
          Rd_entry_d (M := M) n label tw.labelTower ∧
          IsOrbitSlice_d d.X W n g ∧
          (∀ u, M.mem u Xn ↔ Fn0_d n d.X u) ∧
          Rd_entry_d (M := M) label ν d.G ∧
          Ed_push_d d.X Xn ν g U) →
      (∀ n s g Xn ν,
        M.mem n ω →
        Rd_entry_d n s tw.prefixGraph →
        IsOrbitSlice_d d.X W n g →
        Rq_words_d n d.X Xn →
        Rd_entry_d n ν tw.towerGraph →
        ∃ R_hit, M.mem R_hit ν ∧
          ∀ a, M.mem a R_hit →
            ∀ v, Rd_entry_d a v g →
              ∃ q, M.mem q D ∧ Fn0_d n Q q ∧ Td_zip_d s v q) ∧
      (∀ C E, Fn0_d ω C E →
        (∀ n Q', Rd_entry_d n Q' E → ∃ U, Rd_entry_d n U N ∧ M.mem Q' U) →
        ∃ b, Fn0_d ω d.X b ∧ ∀ n Q', Rd_entry_d n Q' E →
          ∃ r, M.mem r Q' ∧ Fn0_d n d.X r ∧ M.MemberSubset r b)) :
    ∃ U_t,
      RQOrbitPoolData (M := M) (ω := ω) (P := d.X) (U_t := U_t) d ∧
      Td_measured_projection_d ω d.X Q D U_t x := by
  obtain ⟨_, W, _, U_t, _, _, N, _, _, _, _, _, _, _, _, _, _, _, hN, hN_spec, _, coh, pool⟩ :=
    tw.buildTdTower Z hw real d m hx
  obtain ⟨tag_hit, complete⟩ := h_tag W U_t N hN hN_spec
  have sections := tw.sections_of_buildTdTower_tag_hit Z hN hN_spec tag_hit
  exact ⟨U_t, pool, N, hN, sections, coh, complete⟩

/-- Assemble `RQOrbitPoolData` and `InternalRealTower.MeasuredBundle` directly
from `tw.buildTdTower`, the base tag-hit hypothesis, and tower completeness. -/
theorem InternalRealTower.buildTdTower_toBundle_of_tag_hit
    {ω R A κ x Q D : M.Domain}
    (hw : M.IsOmega ω)
    (real : Baire_d I ω R)
    (d : RQNodeData (M := M) ω R A κ)
    (m : InternalLabelMaps (M := M) d)
    (hx : M.mem x R)
    (tw : InternalRealTower (M := M) d m x)
    (h_tag : ∀ W U_t N,
      Fn0_d (M := M) ω U_t N →
      (∀ n U, Rd_entry_d (M := M) n U N ↔
        ∃ label Xn g ν,
          M.mem n ω ∧
          Rd_entry_d (M := M) n label tw.labelTower ∧
          IsOrbitSlice_d d.X W n g ∧
          (∀ u, M.mem u Xn ↔ Fn0_d n d.X u) ∧
          Rd_entry_d (M := M) label ν d.G ∧
          Ed_push_d d.X Xn ν g U) →
      (∀ n s g Xn ν,
        M.mem n ω →
        Rd_entry_d n s tw.prefixGraph →
        IsOrbitSlice_d d.X W n g →
        Rq_words_d n d.X Xn →
        Rd_entry_d n ν tw.towerGraph →
        ∃ R_hit, M.mem R_hit ν ∧
          ∀ a, M.mem a R_hit →
            ∀ v, Rd_entry_d a v g →
              ∃ q, M.mem q D ∧ Fn0_d n Q q ∧ Td_zip_d s v q) ∧
      (∀ C E, Fn0_d ω C E →
        (∀ n Q', Rd_entry_d n Q' E → ∃ U, Rd_entry_d n U N ∧ M.mem Q' U) →
        ∃ b, Fn0_d ω d.X b ∧ ∀ n Q', Rd_entry_d n Q' E →
          ∃ r, M.mem r Q' ∧ Fn0_d n d.X r ∧ M.MemberSubset r b)) :
    ∃ U_t,
      RQOrbitPoolData (M := M) (ω := ω) (P := d.X) (U_t := U_t) d ∧
      Nonempty (tw.MeasuredBundle d.X Q D U_t) := by
  obtain ⟨U_t, pool, meas⟩ :=
    tw.buildTdTower_toMeasuredProjection_of_tag_hit Z hw real d m hx h_tag
  exact ⟨U_t, pool, (tw.measuredProjection_iff_bundle).mp meas⟩

end BuildTowerBaseHit

end UltimateL.Sealing.Measure
