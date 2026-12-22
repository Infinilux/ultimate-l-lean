import UltimateL_SteelInternalTowerTree

/-!
# Measure-one tag sections (`Td_section_test_d`) from `InternalRealTower`

Proves the `sections` condition of `Td_measured_projection_d`:

  `∀ n, M.mem n ω → ∃ E, Td_section_test_d ω P Q D x N n E`

by reducing it to the minimal measure-one hypothesis on the base representation
measures `μ_n = d.measures (L(x ↾ n))` along `tw : InternalRealTower d m x`.

No new axioms, no `sorry`, and no standardness assumption on `ω`.
-/

namespace UltimateL.Sealing.Measure

open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal

universe u
variable {M : Structure.{u}}

section TagSectionHelpers

variable (Z : M.Models ZF)
include Z
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- Separation existence of the tag section `E ⊆ X` for any `(n, Q, X, D, s)`. -/
theorem td_tag_section_exists {n Q X D s : M.Domain} :
    ∃ E, Td_tag_section_d n Q X D s E := by
  obtainₛ E, hE :=
    ⟪v ∈ X | ∃ q ∈ D, Fn0_d(n, Q, q) ∧ Td_zip_d(s, v, q)⟫
  exact ⟨E, hE⟩

/-- Extensional uniqueness of `Td_tag_section_d`. -/
theorem td_tag_section_unique {n Q X D s E₁ E₂ : M.Domain}
    (h₁ : Td_tag_section_d n Q X D s E₁)
    (h₂ : Td_tag_section_d n Q X D s E₂) : E₁ = E₂ :=
  Z.1.eq_of_same_members E₁ E₂ fun v => (h₁ v).trans (h₂ v).symm

/-- Exact pullback characterization: under `Ed_push_d Y X μ g U` where `g : Y → X`,
the tag section `E ⊆ X` has `U`-measure one if and only if there is a `μ`-measure-one
subset `R ∈ μ` every element of which maps under `g` to a word `v ∈ X` admitting
a zipped witness `q ∈ D`. -/
theorem td_tag_section_mem_iff_of_ed_push
    {n Q Y X D s μ g U E : M.Domain}
    (hμ : FilterZF.IsFilter_d (ℳ := M) Y μ)
    (hg : Fn0_d Y X g)
    (push : Ed_push_d Y X μ g U)
    (hE : Td_tag_section_d n Q X D s E) :
    M.mem E U ↔
      ∃ R, M.mem R μ ∧
        ∀ a, M.mem a R →
          ∀ v, Rd_entry_d a v g →
            ∃ q, M.mem q D ∧ Fn0_d n Q q ∧ Td_zip_d s v q := by
  have hEX : M.MemberSubset E X := fun v hv => ((hE v).mp hv).1
  constructor
  · intro hEU
    obtain ⟨_, R, hRμ, pull⟩ := (push E).mp hEU
    refine ⟨R, hRμ, fun a haR v hav => ?_⟩
    obtain ⟨_, v', hv'E, hav'⟩ := (pull a).mp haR
    have eqv : v = v' := unique_edge hg hav hav'
    subst v'
    exact ((hE v).mp hv'E).2
  · rintro ⟨R, hRμ, hhit⟩
    obtain ⟨R', pull⟩ := ed_pull_l Z Y g E
    have hRR' : M.MemberSubset R R' := by
      intro a haR
      have haY : M.mem a Y := hμ.1 R hRμ a haR
      obtain ⟨v, hvX, hav⟩ := hg.2.1 a haY
      have hvE : M.mem v E := (hE v).mpr ⟨hvX, hhit a haR v hav⟩
      exact (pull a).mpr ⟨haY, v, hvE, hav⟩
    have hR'Y : M.MemberSubset R' Y := fun a ha => ((pull a).mp ha).1
    have hR'μ : M.mem R' μ := hμ.2.2.1 R R' hRμ hRR' hR'Y
    exact (push E).mpr ⟨hEX, R', hR'μ, pull⟩

/-- Sufficient direction of `td_tag_section_mem_iff_of_ed_push`. -/
theorem td_tag_section_mem_of_ed_push
    {n Q Y X D s μ g U E R : M.Domain}
    (hμ : FilterZF.IsFilter_d (ℳ := M) Y μ)
    (hg : Fn0_d Y X g)
    (push : Ed_push_d Y X μ g U)
    (hE : Td_tag_section_d n Q X D s E)
    (hRμ : M.mem R μ)
    (hhit : ∀ a, M.mem a R →
      ∀ v, Rd_entry_d a v g →
        ∃ q, M.mem q D ∧ Fn0_d n Q q ∧ Td_zip_d s v q) :
    M.mem E U :=
  (td_tag_section_mem_iff_of_ed_push Z hμ hg push hE).mpr ⟨R, hRμ, hhit⟩

/-- Build a single dimension's `Td_section_test_d` witness from a prefix `s = x ↾ n`,
a pushforward `Ed_push_d Y X μ g U`, and a `μ`-measure-one set hitting the tagged
section. -/
theorem td_section_test_of_ed_push
    {ω P Q D x N n U Y X s μ g R : M.Domain}
    (hnU : Rd_entry_d n U N)
    (hX : ∀ v, M.mem v X ↔ Fn0_d n P v)
    (hs_fn : Fn0_d n ω s)
    (hs_sub : M.MemberSubset s x)
    (hμ : FilterZF.IsFilter_d (ℳ := M) Y μ)
    (hg : Fn0_d Y X g)
    (push : Ed_push_d Y X μ g U)
    (hRμ : M.mem R μ)
    (hhit : ∀ a, M.mem a R →
      ∀ v, Rd_entry_d a v g →
        ∃ q, M.mem q D ∧ Fn0_d n Q q ∧ Td_zip_d s v q) :
    ∃ E, Td_section_test_d ω P Q D x N n E := by
  obtain ⟨E, hE⟩ := td_tag_section_exists Z (n := n) (Q := Q) (X := X) (D := D) (s := s)
  have hEU : M.mem E U := td_tag_section_mem_of_ed_push Z hμ hg push hE hRμ hhit
  exact ⟨E, U, X, s, hnU, hEU, hX, hs_fn, hs_sub, hE⟩

end TagSectionHelpers

section RealTowerSections

variable (Z : M.Models ZF)
include Z
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- At a single internal dimension `n ∈ ω`, given `tw : InternalRealTower d m x`,
the orbit pushforward `Ed_push_d d.X Xn (d.measures (L(x ↾ n))) gn U` into `N(n) = U`,
and a measure-one set `R ∈ d.measures (L(x ↾ n))` whose `gn`-images admit zipped
witnesses in `D`, we obtain `∃ E, Td_section_test_d ω d.X Q D x N n E`. -/
theorem InternalRealTower.td_section_test_at
    {ω R_space A T Q D x N n U s Xn gn R_hit : M.Domain}
    {d : RQNodeData (M := M) ω R_space A T}
    {m : InternalLabelMaps (M := M) d}
    (tw : InternalRealTower (M := M) d m x)
    (hs : Rd_entry_d n s tw.prefixGraph)
    (hnU : Rd_entry_d n U N)
    (hXn : Rq_words_d n d.X Xn)
    (hgn : Fn0_d d.X Xn gn)
    (idx : NodeIndex (M := M) ω)
    (hlabel : Rd_entry_d s idx.1 m.L)
    (push : Ed_push_d d.X Xn (d.measures idx) gn U)
    (hRμ : M.mem R_hit (d.measures idx))
    (hhit : ∀ a, M.mem a R_hit →
      ∀ v, Rd_entry_d a v gn →
        ∃ q, M.mem q D ∧ Fn0_d n Q q ∧ Td_zip_d s v q) :
    ∃ E, Td_section_test_d ω d.X Q D x N n E := by
  have _ := hlabel
  obtain ⟨_, hs_fn, hs_sub⟩ := (tw.prefix_spec n s).mp hs
  exact td_section_test_of_ed_push Z hnU hXn hs_fn hs_sub
    (d.good idx).1.1 hgn push hRμ hhit

/-- Full `sections` condition of `Td_measured_projection_d` along an
`InternalRealTower`, reduced to the minimal base measure-one hypothesis at each
internal dimension `n ∈ ω`:

  for every `n ∈ ω`, given `s = x ↾ n` and its `Q`-label `idx = L(s)`, there is a
  `d.measures idx`-measure-one set `R_hit` whose orbit image `gn(R_hit) ⊆ d.X^n`
  is covered by the `D`-tagged words zipped with `s`. -/
theorem InternalRealTower.sections_of_base_measure_one
    {ω R_space A T Q D x U_t N : M.Domain}
    {d : RQNodeData (M := M) ω R_space A T}
    {m : InternalLabelMaps (M := M) d}
    (tw : InternalRealTower (M := M) d m x)
    (fn : Fn0_d ω U_t N)
    (base_hit : ∀ n s μ,
      M.mem n ω →
      Rd_entry_d n s tw.prefixGraph →
      Rd_entry_d n μ tw.towerGraph →
      ∃ U Xn gn R_hit,
        Rd_entry_d n U N ∧
        Rq_words_d n d.X Xn ∧
        Fn0_d d.X Xn gn ∧
        Ed_push_d d.X Xn μ gn U ∧
        M.mem R_hit μ ∧
        ∀ a, M.mem a R_hit →
          ∀ v, Rd_entry_d a v gn →
            ∃ q, M.mem q D ∧ Fn0_d n Q q ∧ Td_zip_d s v q) :
    ∀ n, M.mem n ω → ∃ E, Td_section_test_d ω d.X Q D x N n E := by
  intro n hnω
  have _ := fn
  obtain ⟨s, _hsPref, hs⟩ := tw.prefixFn.2.1 n hnω
  obtain ⟨μ, _hμS, hμ⟩ := tw.towerFn.2.1 n hnω
  obtain ⟨s', hs', hs'μ⟩ := (tw.tower_spec n μ).mp hμ
  have seq : s' = s := unique_edge tw.prefixFn hs' hs
  subst s'
  obtain ⟨l, hsl, _⟩ := (m.measureMap_spec s μ).mp hs'μ
  let idx : NodeIndex (M := M) ω := ⟨l, (m.labelFn.bound_l hsl).2⟩
  have hμeq : μ = d.measures idx := m.measure_eq_chosen idx hsl hs'μ
  obtain ⟨U, Xn, gn, R_hit, hnU, hXn, hgn, push, hRμ, hhit⟩ := base_hit n s μ hnω hs hμ
  rw [hμeq] at push hRμ
  exact tw.td_section_test_at Z hs hnU hXn hgn idx hsl push hRμ hhit

/-- Combine `InternalRealTower.sections_of_base_measure_one` with
`measured_projection_of_succ_rq_project` from `UltimateL_SteelInternalTowerTree`
to obtain `Td_measured_projection_d ω d.X Q D U_t x` directly. -/
theorem InternalRealTower.measured_projection_of_base_measure_one
    {ω R_space A T Q D x U_t N : M.Domain}
    (hw : M.IsOmega ω)
    {d : RQNodeData (M := M) ω R_space A T}
    {m : InternalLabelMaps (M := M) d}
    (tw : InternalRealTower (M := M) d m x)
    (fn : Fn0_d ω U_t N)
    (base_hit : ∀ n s μ,
      M.mem n ω →
      Rd_entry_d n s tw.prefixGraph →
      Rd_entry_d n μ tw.towerGraph →
      ∃ U Xn gn R_hit,
        Rd_entry_d n U N ∧
        Rq_words_d n d.X Xn ∧
        Fn0_d d.X Xn gn ∧
        Ed_push_d d.X Xn μ gn U ∧
        M.mem R_hit μ ∧
        ∀ a, M.mem a R_hit →
          ∀ v, Rd_entry_d a v gn →
            ∃ q, M.mem q D ∧ Fn0_d n Q q ∧ Td_zip_d s v q)
    (succ_step : ∀ k sk U V,
      M.mem k ω → M.mem sk ω → M.SuccessorOf sk k →
      Rd_entry_d k U N → Rd_entry_d sk V N →
      Rq_project_at_d d.X k sk U V)
    (complete : ∀ C E, Fn0_d ω C E →
      (∀ n Q', Rd_entry_d n Q' E → ∃ U, Rd_entry_d n U N ∧ M.mem Q' U) →
      ∃ b, Fn0_d ω d.X b ∧ ∀ n Q', Rd_entry_d n Q' E →
        ∃ r, M.mem r Q' ∧ Fn0_d n d.X r ∧ M.MemberSubset r b) :
    Td_measured_projection_d ω d.X Q D U_t x :=
  measured_projection_of_succ_rq_project Z hw fn
    (tw.sections_of_base_measure_one Z fn base_hit)
    succ_step complete

/-- End-to-end positive projection branch from `InternalRealTower` +
`base_hit` + `succ_step` + `complete`. -/
theorem InternalRealTower.projection_branch_of_base_measure_one
    (CM : M.Models ZFC)
    {ω R_space A T Q F D x U_t N : M.Domain}
    {d : RQNodeData (M := M) ω R_space A T}
    {m : InternalLabelMaps (M := M) d}
    (hw : M.IsOmega ω)
    (pair : M.IsCartesianProduct I Q ω d.X)
    (words : Fseq_space_d I ω Q F)
    (fx : Fn0_d ω ω x)
    (tw : InternalRealTower (M := M) d m x)
    (fn : Fn0_d ω U_t N)
    (base_hit : ∀ n s μ,
      M.mem n ω →
      Rd_entry_d n s tw.prefixGraph →
      Rd_entry_d n μ tw.towerGraph →
      ∃ U Xn gn R_hit,
        Rd_entry_d n U N ∧
        Rq_words_d n d.X Xn ∧
        Fn0_d d.X Xn gn ∧
        Ed_push_d d.X Xn μ gn U ∧
        M.mem R_hit μ ∧
        ∀ a, M.mem a R_hit →
          ∀ v, Rd_entry_d a v gn →
            ∃ q, M.mem q D ∧ Fn0_d n Q q ∧ Td_zip_d s v q)
    (succ_step : ∀ k sk U V,
      M.mem k ω → M.mem sk ω → M.SuccessorOf sk k →
      Rd_entry_d k U N → Rd_entry_d sk V N →
      Rq_project_at_d d.X k sk U V)
    (complete : ∀ C E, Fn0_d ω C E →
      (∀ n Q', Rd_entry_d n Q' E → ∃ U, Rd_entry_d n U N ∧ M.mem Q' U) →
      ∃ b, Fn0_d ω d.X b ∧ ∀ n Q', Rd_entry_d n Q' E →
        ∃ r, M.mem r Q' ∧ Fn0_d n d.X r ∧ M.MemberSubset r b) :
    Tp_projection_d I ω ω Q F D x :=
  Td_measured_projection_d.branch_l Z CM
    (tw.measured_projection_of_base_measure_one Z hw fn base_hit succ_step complete)
    hw pair words fx

end RealTowerSections

end UltimateL.Sealing.Measure
