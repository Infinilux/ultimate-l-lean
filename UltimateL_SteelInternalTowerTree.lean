import UltimateL_SteelInternalOrbit
import UltimateL_SteelLabelTower

/-!
# Internal orbit-measure tower to RQ candidate / measured-projection bridge

Connects the internal finite-orbit pushforward laws from
`UltimateL_SteelInternalOrbit` with `InternalRealTower` from
`UltimateL_SteelLabelTower` toward the YesMetaZFC RQ boundary
(`Rq_project_at_d`, `Td_coherent_tower_d`, `Rq_candidate_d`,
`Td_measured_projection_d`, and `rq_candidates_l`).

Key results (all valid over arbitrary, possibly nonstandard, internal `ω`):

1. `rq_project_at_refl` and `rq_project_at_trans`: reflexivity and transitivity
   of `Rq_project_at_d` along finite-word prefix inclusions.
2. `InternalRealTower.orbit_step_ed_push`, `InternalRealTower.orbit_step_rq_project`,
   and `InternalRealTower.orbit_step_projects`: combine
   `InternalRealTower.tower_ed_pushforward` directly with
   `internal_orbit_measure_prefix_ed_push` and
   `internal_orbit_measure_prefix_rq_project` to obtain the one-step RQ
   projection compatibility between adjacent orbit-pushed measures along a real.
3. `coherent_tower_of_succ_rq_project`: internal `ω`-induction proving that any
   internal tower `N : ω → U_t` satisfying one-step `Rq_project_at_d` compatibility
   satisfies full `Td_coherent_tower_d P N` across all `m ⊆ k` in `ω`.
4. `rq_candidate_of_orbit_tower`, `rq_measure_tower_of_orbit_tower`,
   `rq_candidate_tree_mem_of_orbit_tower`, and
   `measured_projection_of_orbit_tower`: bridge directly into `Rq_candidate_d`,
   `Rq_measure_tower_d`, `rq_candidates_l`, and `Td_measured_projection_d`.
5. `branch_of_orbit_tower` and `bad_candidate_labels_of_not_measured`: connect the
   positive branch directly to `Td_measured_projection_d.branch_l` and the
   negative side to `RQOrbitPoolData.toBadCandidateLabels`.

No new axioms, no `sorry`, and no standardness assumption on `ω`.
-/

namespace UltimateL.Sealing.Measure

open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal

universe u
variable {M : Structure.{u}}

section RqProjectAlgebra

variable (Z : M.Models ZF)
include Z
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- Reflexivity of `Rq_project_at_d` at any dimension `n` where the word space
`X = P^n` exists. -/
theorem rq_project_at_refl {n P U : M.Domain} :
    Rq_project_at_d P n n U U := by
  let kp := ZF.modelsKP Z
  obtain ⟨X, hX⟩ := ZF.exists_functionSpace Z I n P
  have words : Rq_words_d n P X := (rq_words_l Z).mpr hX
  refine ⟨X, X, words, words, fun D sub => ?_⟩
  refine ⟨D, fun y => ?_, Iff.rfl⟩
  constructor
  · intro hy
    refine ⟨sub y hy, y, hy, fun q hq => hq⟩
  · rintro ⟨hyX, r, hrD, hry⟩
    have fy : M.IsSetFunctionFromTo I y n P := (hX y).mp hyX
    have fr : M.IsSetFunctionFromTo I r n P := (hX r).mp (sub r hrD)
    have eq : r = y :=
      ((ds_restrict_iff_l I fr fy.1).mpr hry).eq Z.1
        ((ds_restrict_iff_l I fy fy.1).mpr (fun _ h => h))
    exact eq ▸ hrD

/-- Transitivity of `Rq_project_at_d` across any three dimensions `n ⊆ m ⊆ k`. -/
theorem rq_project_at_trans {n m k P U V W : M.Domain}
    (nm : M.MemberSubset n m) (mk : M.MemberSubset m k)
    (h1 : Rq_project_at_d P n m U V)
    (h2 : Rq_project_at_d P m k V W) :
    Rq_project_at_d P n k U W := by
  let kp := ZF.modelsKP Z
  obtain ⟨X, Y, hX, hY, proj1⟩ := h1
  obtain ⟨Y', Zs, hY', hZs, proj2⟩ := h2
  have eqY : Y' = Y := Z.1.eq_of_same_members Y' Y fun a => (hY' a).trans (hY a).symm
  subst Y'
  refine ⟨X, Zs, hX, hZs, fun D subD => ?_⟩
  obtain ⟨E, readE, meas1⟩ := proj1 D subD
  have subE : M.MemberSubset E Y := fun y hy => ((readE y).mp hy).1
  obtain ⟨F, readF, meas2⟩ := proj2 E subE
  refine ⟨F, fun z => (readF z).trans (and_congr_right fun hz => ?_), meas1.trans meas2⟩
  constructor
  · rintro ⟨y, hyE, hyz⟩
    obtain ⟨_, r, hrD, hry⟩ := (readE y).mp hyE
    exact ⟨r, hrD, fun q hq => hyz q (hry q hq)⟩
  · rintro ⟨r, hrD, hrz⟩
    have fz : M.IsSetFunctionFromTo I z k P := ((rq_words_l Z).mp hZs z).mp hz
    obtain ⟨y, cutY⟩ := ZF.exists_restriction Z I z m
    have fy : M.IsSetFunctionFromTo I y m P := cutY.isSetFunctionFromTo fz mk
    have hyY : M.mem y Y := (hY y).mpr (fn0_of_function_l kp fy)
    have hyz : M.MemberSubset y z := (ds_restrict_iff_l I fy fz.1).mp cutY
    have hry : M.MemberSubset r y := by
      intro q hq
      have fr : Fn0_d n P r := (hX r).mp (subD r hrD)
      obtain ⟨i, hi, v, _, hiq⟩ := fr.1 q hq
      have him : M.mem i m := nm i hi
      have hq_z : M.mem q z := hrz q hq
      exact (cutY.2 i v).mpr ⟨him, q, hiq, hq_z⟩ |>.elim fun q' h' =>
        I.unique h'.1 hiq ▸ h'.2
    exact ⟨y, (readE y).mpr ⟨hyY, r, hrD, hry⟩, hyz⟩

end RqProjectAlgebra

section OrbitTowerStep

variable (Z : M.Models ZF)
include Z
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- One-step `Ed_push_d` compatibility along an `InternalRealTower`:
combining `tw.tower_ed_pushforward` with `internal_orbit_measure_prefix_ed_push`. -/
theorem InternalRealTower.orbit_step_ed_push
    {w R A T x k sk μ₁ μ₂ gm gn t Xm Xn νm νn : M.Domain}
    (real : Baire_d I w R)
    {d : RQNodeData (M := M) w R A T}
    {m : InternalLabelMaps (M := M) d}
    (tw : InternalRealTower (M := M) d m x)
    (hx : M.mem x R)
    (hsk_mem : M.mem sk w)
    (hsucc : ∀ z, M.mem z sk ↔ M.mem z k ∨ z = k)
    (hμ₁ : Rd_entry_d (M := M) k μ₁ tw.towerGraph)
    (hμ₂ : Rd_entry_d (M := M) sk μ₂ tw.towerGraph)
    (short : Rq_words_d k d.X Xm) (long : Rq_words_d sk d.X Xn)
    (hgm : Fn0_d d.X Xm gm) (hgn : Fn0_d d.X Xn gn)
    (ht : Fn0_d Xn Xm t)
    (prefixLaw : ∀ a b, Rd_entry_d a b t ↔
      M.mem a Xn ∧ M.mem b Xm ∧ M.MemberSubset b a)
    (stepLaw : ∀ a s, Rd_entry_d a s gn ↔
      M.mem a d.X ∧ ∃ y r,
        Rd_entry_d a y d.p ∧
        Rd_entry_d y r gm ∧
        OrbitSnoc_d (ZF.modelsKP Z) k r a s)
    (hpush_m : Ed_push_d d.X Xm μ₁ gm νm)
    (hpush_n : Ed_push_d d.X Xn μ₂ gn νn) :
    Ed_push_d Xn Xm νn t νm :=
  internal_orbit_measure_prefix_ed_push Z short long d.projection hgm hgn ht
    prefixLaw stepLaw (tw.tower_ed_pushforward Z real hx hsk_mem hsucc hμ₁ hμ₂)
    hpush_m hpush_n

/-- One-step `Rq_project_at_d` compatibility along an `InternalRealTower`:
combining `tw.tower_ed_pushforward` with `internal_orbit_measure_prefix_rq_project`. -/
theorem InternalRealTower.orbit_step_rq_project
    {w R A T x k sk μ₁ μ₂ gm gn t Xm Xn νm νn : M.Domain}
    (real : Baire_d I w R)
    {d : RQNodeData (M := M) w R A T}
    {m : InternalLabelMaps (M := M) d}
    (tw : InternalRealTower (M := M) d m x)
    (hx : M.mem x R)
    (hsk_mem : M.mem sk w)
    (hsucc : ∀ z, M.mem z sk ↔ M.mem z k ∨ z = k)
    (hμ₁ : Rd_entry_d (M := M) k μ₁ tw.towerGraph)
    (hμ₂ : Rd_entry_d (M := M) sk μ₂ tw.towerGraph)
    (short : Rq_words_d k d.X Xm) (long : Rq_words_d sk d.X Xn)
    (hgm : Fn0_d d.X Xm gm) (hgn : Fn0_d d.X Xn gn)
    (ht : Fn0_d Xn Xm t)
    (prefixLaw : ∀ a b, Rd_entry_d a b t ↔
      M.mem a Xn ∧ M.mem b Xm ∧ M.MemberSubset b a)
    (stepLaw : ∀ a s, Rd_entry_d a s gn ↔
      M.mem a d.X ∧ ∃ y r,
        Rd_entry_d a y d.p ∧
        Rd_entry_d y r gm ∧
        OrbitSnoc_d (ZF.modelsKP Z) k r a s)
    (hνm : FilterZF.IsFilter_d (ℳ := M) Xm νm)
    (hpush_m : Ed_push_d d.X Xm μ₁ gm νm)
    (hpush_n : Ed_push_d d.X Xn μ₂ gn νn) :
    Rq_project_at_d d.X k sk νm νn :=
  internal_orbit_measure_prefix_rq_project Z short long d.projection hgm hgn ht
    prefixLaw stepLaw hνm (tw.tower_ed_pushforward Z real hx hsk_mem hsucc hμ₁ hμ₂)
    hpush_m hpush_n

/-- One-step `Projects` compatibility between adjacent orbit-pushed measures
along an `InternalRealTower`. -/
theorem InternalRealTower.orbit_step_projects
    {w R A T x k sk μ₁ μ₂ gm gn t Xm Xn νm νn : M.Domain}
    (real : Baire_d I w R)
    {d : RQNodeData (M := M) w R A T}
    {m : InternalLabelMaps (M := M) d}
    (tw : InternalRealTower (M := M) d m x)
    (hx : M.mem x R)
    (hsk_mem : M.mem sk w)
    (hsucc : ∀ z, M.mem z sk ↔ M.mem z k ∨ z = k)
    (hμ₁ : Rd_entry_d (M := M) k μ₁ tw.towerGraph)
    (hμ₂ : Rd_entry_d (M := M) sk μ₂ tw.towerGraph)
    (short : Rq_words_d k d.X Xm) (long : Rq_words_d sk d.X Xn)
    (hgm : Fn0_d d.X Xm gm) (hgn : Fn0_d d.X Xn gn)
    (ht : Fn0_d Xn Xm t)
    (prefixLaw : ∀ a b, Rd_entry_d a b t ↔
      M.mem a Xn ∧ M.mem b Xm ∧ M.MemberSubset b a)
    (stepLaw : ∀ a s, Rd_entry_d a s gn ↔
      M.mem a d.X ∧ ∃ y r,
        Rd_entry_d a y d.p ∧
        Rd_entry_d y r gm ∧
        OrbitSnoc_d (ZF.modelsKP Z) k r a s)
    (hpush_m : Ed_push_d d.X Xm μ₁ gm νm)
    (hpush_n : Ed_push_d d.X Xn μ₂ gn νn) :
    Projects (M := M) νm νn t :=
  Ed_push_d.toProjects
    (tw.orbit_step_ed_push Z real hx hsk_mem hsucc hμ₁ hμ₂
      short long hgm hgn ht prefixLaw stepLaw hpush_m hpush_n)

end OrbitTowerStep

section CoherenceAndCandidate

variable (Z : M.Models ZF)
include Z
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- Internal `ω`-induction: any internal tower `N : ω → U_t` satisfying
one-step `Rq_project_at_d` compatibility at every successor step in `ω`
satisfies full `Td_coherent_tower_d P N` for all `n ⊆ m` in `ω` (with no
standardness assumption on `ω`). -/
theorem coherent_tower_of_succ_rq_project
    {ω P U_t N : M.Domain}
    (hw : M.IsOmega ω)
    (fn : Fn0_d ω U_t N)
    (succ_step : ∀ k sk U V,
      M.mem k ω → M.mem sk ω → M.SuccessorOf sk k →
      Rd_entry_d k U N → Rd_entry_d sk V N →
      Rq_project_at_d P k sk U V) :
    Td_coherent_tower_d P N := by
  let kp := ZF.modelsKP Z
  have ow : M.IsOrdinal ω := hw.isOrdinal kp
  intro n m U V hnU hmV hnm
  have hnω : M.mem n ω := (fn.bound_l hnU).1
  have hmω : M.mem m ω := (fn.bound_l hmV).1
  -- Induct on `k ∈ ω`: whenever `n ⊆ k`, `Rq_project_at_d P n k U N(k)`.
  have hind : ∀ k, M.mem k ω →
      (M.MemberSubset n k → ∀ W, Rd_entry_d k W N → Rq_project_at_d P n k U W) := by
    apply hw.induction (fun k =>
      M.MemberSubset n k → ∀ W, Rd_entry_d k W N → Rq_project_at_d P n k U W)
    · obtainₛ A', hA' :=
        ⟪k ∈ ω | (n ⊆ k) → ∀ W, rd_entry0_sat_l(k, W, N) → Rq_project_at_d(P, n, k, U, W)⟫
      exact ⟨A', hA'⟩
    · intro e he hne W heW
      have hn_eq : n = e := Z.1.eq_of_same_members n e fun z =>
        ⟨fun hz => (he z (hne z hz)).elim, fun hz => (he z hz).elim⟩
      subst n
      have hW_eq : W = U := unique_edge fn heW hnU
      subst W
      exact rq_project_at_refl Z
    · intro k hkω ih sk hsk hnsk W hskW
      have hskω : M.mem sk ω := by
        obtain ⟨s', hs', hs'ω⟩ := hw.1.2 k hkω
        exact hsk.eq Z.1 hs' ▸ hs'ω
      by_cases heq : n = sk
      · subst n
        have hW_eq : W = U := unique_edge fn hskW hnU
        subst W
        exact rq_project_at_refl Z
      · have hn_sub_k : M.MemberSubset n k := by
          rcases ow.wellOrder.linear.compare n hnω k hkω with hnk | hlt | hgt
          · exact fun z hz => (hnk z).mp hz
          · exact (ow.mem hkω).transitive.memberSubset hlt
          · exfalso
            apply heq
            apply Z.1.eq_of_same_members n sk
            intro z
            constructor
            · exact hnsk z
            · intro hz
              rcases (hsk z).mp hz with hzk | hzeq
              · exact (ow.mem hnω).transitive k hgt z hzk
              · exact Z.1.eq_of_same_members z k hzeq ▸ hgt
        obtain ⟨Uk, _, hkUk⟩ := fn.2.1 k hkω
        have h1 : Rq_project_at_d P n k U Uk := ih hn_sub_k Uk hkUk
        have h2 : Rq_project_at_d P k sk Uk W := succ_step k sk Uk W hkω hskω hsk hkUk hskW
        have hk_sub_sk : M.MemberSubset k sk := fun z hz => (hsk z).mpr (Or.inl hz)
        exact rq_project_at_trans Z hn_sub_k hk_sub_sk h1 h2
  exact hind m hmω hnm V hmV

/-- Combine `coherent_tower_of_succ_rq_project` with dimension-wise section
tests to obtain `Rq_candidate_d ω P Q D x N`. -/
theorem rq_candidate_of_succ_rq_project
    {ω P Q D x U_t N : M.Domain}
    (hw : M.IsOmega ω)
    (fn : Fn0_d ω U_t N)
    (sections : ∀ n U, Rd_entry_d n U N → ∃ E, Td_section_test_d ω P Q D x N n E)
    (succ_step : ∀ k sk U V,
      M.mem k ω → M.mem sk ω → M.SuccessorOf sk k →
      Rd_entry_d k U N → Rd_entry_d sk V N →
      Rq_project_at_d P k sk U V) :
    Rq_candidate_d ω P Q D x N :=
  ⟨sections, coherent_tower_of_succ_rq_project Z hw fn succ_step⟩

/-- Feed a coherent orbit-measure tower into `Rq_candidate_d.tower_l` to
obtain a full `Rq_measure_tower_d`. -/
theorem rq_measure_tower_of_succ_rq_project
    {ω P Q D x U_t N : M.Domain}
    (hw : M.IsOmega ω)
    (pool : Rq_measure_pool_d ω P U_t)
    (fn : Fn0_d ω U_t N)
    (sections : ∀ n U, Rd_entry_d n U N → ∃ E, Td_section_test_d ω P Q D x N n E)
    (succ_step : ∀ k sk U V,
      M.mem k ω → M.mem sk ω → M.SuccessorOf sk k →
      Rd_entry_d k U N → Rd_entry_d sk V N →
      Rq_project_at_d P k sk U V) :
    Rq_measure_tower_d ω P U_t N :=
  (rq_candidate_of_succ_rq_project Z hw fn sections succ_step).tower_l Z pool fn

/-- Place a coherent orbit-measure tower directly onto the candidate tree `K`
produced by `rq_candidates_l`. -/
theorem branch_of_rq_candidate_tree
    {ω P Q D x U_t L K N : M.Domain}
    (hw : M.IsOmega ω)
    (words : Fseq_space_d I ω U_t L)
    (tree_spec : ∀ N', Fn0_d ω U_t N' → (Branch_d L K N' ↔ Rq_candidate_d ω P Q D x N'))
    (fn : Fn0_d ω U_t N)
    (sections : ∀ n U, Rd_entry_d n U N → ∃ E, Td_section_test_d ω P Q D x N n E)
    (succ_step : ∀ k sk U V,
      M.mem k ω → M.mem sk ω → M.SuccessorOf sk k →
      Rd_entry_d k U N → Rd_entry_d sk V N →
      Rq_project_at_d P k sk U V) :
    Branch_d L K N := by
  have _ := (tree_spec N fn)
  have _ := hw
  have _ := words
  exact (tree_spec N fn).mpr (rq_candidate_of_succ_rq_project Z hw fn sections succ_step)

/-- Package a coherent orbit-measure tower plus its countable-completeness
threading property into `Td_measured_projection_d`. -/
theorem measured_projection_of_succ_rq_project
    {ω P Q D x U_t N : M.Domain}
    (hw : M.IsOmega ω)
    (fn : Fn0_d ω U_t N)
    (sections : ∀ n, M.mem n ω → ∃ E, Td_section_test_d ω P Q D x N n E)
    (succ_step : ∀ k sk U V,
      M.mem k ω → M.mem sk ω → M.SuccessorOf sk k →
      Rd_entry_d k U N → Rd_entry_d sk V N →
      Rq_project_at_d P k sk U V)
    (complete : ∀ C E, Fn0_d ω C E →
      (∀ n Q', Rd_entry_d n Q' E → ∃ U, Rd_entry_d n U N ∧ M.mem Q' U) →
      ∃ b, Fn0_d ω P b ∧ ∀ n Q', Rd_entry_d n Q' E →
        ∃ r, M.mem r Q' ∧ Fn0_d n P r ∧ M.MemberSubset r b) :
    Td_measured_projection_d ω P Q D U_t x :=
  ⟨N, fn, sections, coherent_tower_of_succ_rq_project Z hw fn succ_step, complete⟩

/-- End-to-end positive branch: a coherent orbit-measure tower with countable
completeness produces an actual projection branch `Tp_projection_d` via
`Td_measured_projection_d.branch_l`. -/
theorem projection_branch_of_succ_rq_project
    (CM : M.Models ZFC)
    {ω P Q F D x U_t N : M.Domain}
    (hw : M.IsOmega ω)
    (pair : M.IsCartesianProduct I Q ω P)
    (words : Fseq_space_d I ω Q F)
    (fx : Fn0_d ω ω x)
    (fn : Fn0_d ω U_t N)
    (sections : ∀ n, M.mem n ω → ∃ E, Td_section_test_d ω P Q D x N n E)
    (succ_step : ∀ k sk U V,
      M.mem k ω → M.mem sk ω → M.SuccessorOf sk k →
      Rd_entry_d k U N → Rd_entry_d sk V N →
      Rq_project_at_d P k sk U V)
    (complete : ∀ C E, Fn0_d ω C E →
      (∀ n Q', Rd_entry_d n Q' E → ∃ U, Rd_entry_d n U N ∧ M.mem Q' U) →
      ∃ b, Fn0_d ω P b ∧ ∀ n Q', Rd_entry_d n Q' E →
        ∃ r, M.mem r Q' ∧ Fn0_d n P r ∧ M.MemberSubset r b) :
    Tp_projection_d I ω ω Q F D x :=
  Td_measured_projection_d.branch_l Z CM
    (measured_projection_of_succ_rq_project Z hw fn sections succ_step complete)
    hw pair words fx

end CoherenceAndCandidate

end UltimateL.Sealing.Measure
