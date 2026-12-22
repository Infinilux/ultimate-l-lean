import UltimateL_SteelRQAdapter
import UltimateL_SteelRQProjection

/-!
# Internal label maps, real-prefix extraction, and measure tower over nonstandard `ω`

Given `Z : M.Models ZF`, `real : Baire_d I w R`, a `RQNodeData` structure `d`,
its internal label maps `m : InternalLabelMaps d`, and a real `x ∈ R`:

1. Packages the internal finite-prefix space `Pref`, label map `L : Pref → w`,
   and measure assignment `μMap : Pref → d.S`.
2. Constructs the single internal function graph `prefixGraph : w → m.Pref`
   sending each internal `k ∈ w` to `x ↾ k`.
3. Proves internally for every `k ∈ w` and successor `sk ∈ w` that
   `Step (M := M) d.Q x n₁ n₂` holds for `n₁ = L(x ↾ k)` and `n₂ = L(x ↾ sk)`.
4. Composes `prefixGraph` with `m.μMap` to obtain one internal function graph
   `towerGraph : w → d.S` sending `k ↦ μ_k(x)`, and proves
   `Projects (M := M) μ₁ μ₂ d.p` and `Ed_push_d d.X d.X μ₂ d.p μ₁` for every
   internal `k ∈ w` and successor `sk ∈ w`.
-/

namespace UltimateL.Sealing.Measure

open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal

universe u
variable {M : Structure.{u}}

/-- Internal finite-prefix space `Pref`, label map `L : Pref → w`, and
measure map `μMap : Pref → d.S` associated to `d : RQNodeData`. -/
structure InternalLabelMaps {w R A T : M.Domain}
    (d : RQNodeData (M := M) w R A T) where
  Pref : M.Domain
  mem_Pref : ∀ s, M.mem s Pref ↔ ∃ k, M.mem k w ∧ Fn0_d (M := M) k w s
  L : M.Domain
  labelFn : Fn0_d (M := M) Pref w L
  label_spec : ∀ s n, Rd_entry_d (M := M) s n L ↔
    M.mem s Pref ∧ Rd_entry_d (M := M) n s d.Q
  μMap : M.Domain
  measureMapFn : Fn0_d (M := M) Pref d.S μMap
  measureMap_spec : ∀ s μ, Rd_entry_d (M := M) s μ μMap ↔
    ∃ n, Rd_entry_d (M := M) s n L ∧ Rd_entry_d (M := M) n μ d.G

theorem InternalLabelMaps.measure_eq_chosen {w R A T s μ : M.Domain}
    {d : RQNodeData (M := M) w R A T}
    (m : InternalLabelMaps (M := M) d)
    (idx : NodeIndex (M := M) w)
    (hl : Rd_entry_d (M := M) s idx.1 m.L)
    (hm : Rd_entry_d (M := M) s μ m.μMap) :
    μ = d.measures idx := by
  obtain ⟨n', hsn', hn'μ⟩ := (m.measureMap_spec s μ).mp hm
  have hneq : n' = idx.1 := unique_edge m.labelFn hsn' hl
  subst hneq
  exact unique_edge d.measureGraph hn'μ (d.measureRows idx)

theorem InternalLabelMaps.step_of_prefix_extension {w R A T x s t n₁ n₂ b : M.Domain}
    {d : RQNodeData (M := M) w R A T}
    (m : InternalLabelMaps (M := M) d)
    (hl₁ : Rd_entry_d (M := M) s n₁ m.L)
    (hl₂ : Rd_entry_d (M := M) t n₂ m.L)
    (hst : M.MemberSubset s t)
    (htx : M.MemberSubset t x)
    (hbt : M.mem b t)
    (hbs : ¬ M.mem b s)
    (huniq : ∀ c, M.mem c t → ¬ M.mem c s → c = b) :
    Step (M := M) d.Q x n₁ n₂ :=
  ⟨s, t, ((m.label_spec s n₁).mp hl₁).2, ((m.label_spec t n₂).mp hl₂).2,
    hst, htx, b, hbt, hbs, huniq⟩

/-- Internal real-prefix map `k ↦ x ↾ k` together with its composed
measure tower `k ↦ μ_k(x)` along a real `x ∈ R`, coded as single internal
function graphs inside `M`. -/
structure InternalRealTower {w R A T : M.Domain}
    (d : RQNodeData (M := M) w R A T)
    (m : InternalLabelMaps (M := M) d)
    (x : M.Domain) where
  prefixGraph : M.Domain
  prefixFn : Fn0_d (M := M) w m.Pref prefixGraph
  prefix_spec : ∀ k s, Rd_entry_d (M := M) k s prefixGraph ↔
    M.mem k w ∧ Fn0_d (M := M) k w s ∧ M.MemberSubset s x
  labelTower : M.Domain
  labelTowerFn : Fn0_d (M := M) w w labelTower
  labelTower_spec : ∀ k n, Rd_entry_d (M := M) k n labelTower ↔
    ∃ s, Rd_entry_d (M := M) k s prefixGraph ∧ Rd_entry_d (M := M) s n m.L
  towerGraph : M.Domain
  towerFn : Fn0_d (M := M) w d.S towerGraph
  tower_spec : ∀ k μ, Rd_entry_d (M := M) k μ towerGraph ↔
    ∃ s, Rd_entry_d (M := M) k s prefixGraph ∧ Rd_entry_d (M := M) s μ m.μMap

/-- Build `k ↦ x ↾ k`, `k ↦ L(x ↾ k)`, and `k ↦ μ_k(x)` inside `M` for any
real `x ∈ R`, with no standardness assumption on `w`. -/
theorem InternalLabelMaps.buildRealTower
    (Z : M.Models ZF)
    {w R A T x : M.Domain}
    (real : Baire_d (kp_pair_l (ZF.modelsKP Z)) w R)
    (d : RQNodeData (M := M) w R A T)
    (m : InternalLabelMaps (M := M) d)
    (hx : M.mem x R) :
    Nonempty (InternalRealTower (M := M) d m x) := by
  let I := kp_pair_l (ZF.modelsKP Z)
  have fx := (real.2 x).mp hx
  let Pref := m.Pref
  obtainₛ (point) prefixGraph, pFn, pLaw :=
    ⟪k ∈ w ↦ s ∈ Pref | fn0_sat_l(k, w, s) ∧ s ⊆ x⟫ using I
  case value =>
    intro k hk
    obtain ⟨s, fs, cut, uniq⟩ := ds_prefix_l I Z real.1 fx hk
    have fs0 : Fn0_d (M := M) k w s := fn0_of_function_l (ZF.modelsKP Z) fs
    have hsPref : M.mem s Pref := (m.mem_Pref s).mpr ⟨k, hk, fs0⟩
    have hsSub : M.MemberSubset s x := (ds_restrict_iff_l I fs fx.1).mp cut
    refine ⟨s, hsPref, ⟨fs0, hsSub⟩, ?_⟩
    rintro t ⟨ft0, htSub⟩
    have ft := fn0_function_l (ZF.modelsKP Z) ft0
    have hcut := (ds_restrict_iff_l I ft fx.1).mpr htSub
    exact (uniq t hcut).symm
  have prefixFn : Fn0_d (M := M) w Pref prefixGraph :=
    fn0_of_function_l (ZF.modelsKP Z) pFn
  have prefix_spec : ∀ k s, Rd_entry_d (M := M) k s prefixGraph ↔
      M.mem k w ∧ Fn0_d (M := M) k w s ∧ M.MemberSubset s x := by
    intro k s
    constructor
    · intro h
      have hk := (prefixFn.bound_l h).1
      exact ⟨hk, ((pLaw k s).mp h).2⟩
    · rintro ⟨hk, fs0, hsub⟩
      obtain ⟨t, _ht, kt⟩ := prefixFn.2.1 k hk
      have ⟨ft0, htSub⟩ := ((pLaw k t).mp kt).2
      obtain ⟨u, _fu, _cu, uniq⟩ := ds_prefix_l I Z real.1 fx hk
      have hsu : s = u :=
        uniq s ((ds_restrict_iff_l I (fn0_function_l (ZF.modelsKP Z) fs0) fx.1).mpr hsub)
      have htu : t = u :=
        uniq t ((ds_restrict_iff_l I (fn0_function_l (ZF.modelsKP Z) ft0) fx.1).mpr htSub)
      exact (htu.trans hsu.symm) ▸ kt
  obtain ⟨labelTower, lCompFn, lCompSpec⟩ :=
    ZF.exists_compositionFunction Z I pFn
      (fn0_function_l (ZF.modelsKP Z) m.labelFn)
  obtain ⟨towerGraph, mCompFn, mCompSpec⟩ :=
    ZF.exists_compositionFunction Z I pFn
      (fn0_function_l (ZF.modelsKP Z) m.measureMapFn)
  have labelTower_spec : ∀ k n, Rd_entry_d (M := M) k n labelTower ↔
      ∃ s, Rd_entry_d (M := M) k s prefixGraph ∧ Rd_entry_d (M := M) s n m.L := by
    intro k n
    constructor
    · intro h
      exact ((lCompSpec k n).mp h).2
    · rintro ⟨s, ks, sn⟩
      exact (lCompSpec k n).mpr ⟨(prefixFn.bound_l ks).1, s, ks, sn⟩
  have tower_spec : ∀ k μ, Rd_entry_d (M := M) k μ towerGraph ↔
      ∃ s, Rd_entry_d (M := M) k s prefixGraph ∧ Rd_entry_d (M := M) s μ m.μMap := by
    intro k μ
    constructor
    · intro h
      exact ((mCompSpec k μ).mp h).2
    · rintro ⟨s, ks, sμ⟩
      exact (mCompSpec k μ).mpr ⟨(prefixFn.bound_l ks).1, s, ks, sμ⟩
  exact ⟨{
    prefixGraph := prefixGraph
    prefixFn := prefixFn
    prefix_spec := prefix_spec
    labelTower := labelTower
    labelTowerFn := fn0_of_function_l (ZF.modelsKP Z) lCompFn
    labelTower_spec := labelTower_spec
    towerGraph := towerGraph
    towerFn := fn0_of_function_l (ZF.modelsKP Z) mCompFn
    tower_spec := tower_spec
  }⟩

/-- For every `k ∈ w` and its internal successor `sk ∈ w`, the unique
`Q`-labels of `x ↾ k` and `x ↾ sk` satisfy `Step (M := M) d.Q x n₁ n₂`. -/
theorem InternalRealTower.step_succ
    (Z : M.Models ZF)
    {w R A T x k sk s t n₁ n₂ : M.Domain}
    (real : Baire_d (kp_pair_l (ZF.modelsKP Z)) w R)
    {d : RQNodeData (M := M) w R A T}
    {m : InternalLabelMaps (M := M) d}
    (tw : InternalRealTower (M := M) d m x)
    (hx : M.mem x R)
    (_hsk_mem : M.mem sk w)
    (hsucc : ∀ z, M.mem z sk ↔ M.mem z k ∨ z = k)
    (hs : Rd_entry_d (M := M) k s tw.prefixGraph)
    (ht : Rd_entry_d (M := M) sk t tw.prefixGraph)
    (hl₁ : Rd_entry_d (M := M) s n₁ m.L)
    (hl₂ : Rd_entry_d (M := M) t n₂ m.L) :
    Step (M := M) d.Q x n₁ n₂ := by
  let I := kp_pair_l (ZF.modelsKP Z)
  have fx := (real.2 x).mp hx
  obtain ⟨hk, fs, sx⟩ := (tw.prefix_spec k s).mp hs
  obtain ⟨_hsk, ft, tx⟩ := (tw.prefix_spec sk t).mp ht
  have hst : M.MemberSubset s t := by
    intro p hp
    obtain ⟨i, hi, y, hy, kip⟩ := fs.1 p hp
    have hi_sk : M.mem i sk := (hsucc i).mpr (.inl hi)
    have hiy_x : Rd_entry_d (M := M) i y x := ⟨p, kip, sx p hp⟩
    obtain ⟨y', hy', hiy'_t⟩ := ft.2.1 i hi_sk
    obtain ⟨q, kiq, hq_t⟩ := hiy'_t
    have hiy'_x : Rd_entry_d (M := M) i y' x := ⟨q, kiq, tx q hq_t⟩
    have hyy' : y' = y :=
      unique_edge (fn0_of_function_l (ZF.modelsKP Z) fx) hiy'_x hiy_x
    subst hyy'
    have hpq : p = q := I.unique kip kiq
    exact hpq ▸ hq_t
  have hk_sk : M.mem k sk := (hsucc k).mpr (.inr rfl)
  obtain ⟨y_k, _hy_k, hk_yk_t⟩ := ft.2.1 k hk_sk
  obtain ⟨b, kb, hbt⟩ := hk_yk_t
  have hbs : ¬ M.mem b s := by
    intro hb_s
    obtain ⟨i, hi, y, _hy, kib⟩ := fs.1 b hb_s
    obtain ⟨hki, _⟩ := kpair_injective_l M kb kib
    subst hki
    exact KP.mem_irrefl_d (ZF.modelsKP Z) k hi
  have huniq : ∀ c, M.mem c t → ¬ M.mem c s → c = b := by
    intro c hct hcs
    obtain ⟨i, hi_sk, y, _hy, kic⟩ := ft.1 c hct
    rcases (hsucc i).mp hi_sk with hi_k | hik
    · exfalso
      obtain ⟨y', _hy', hiy'_s⟩ := fs.2.1 i hi_k
      obtain ⟨p, kip, hps⟩ := hiy'_s
      have hiy'_x : Rd_entry_d (M := M) i y' x := ⟨p, kip, sx p hps⟩
      have hiy_x : Rd_entry_d (M := M) i y x := ⟨c, kic, tx c hct⟩
      have hyy' : y = y' :=
        unique_edge (fn0_of_function_l (ZF.modelsKP Z) fx) hiy_x hiy'_x
      subst hyy'
      have hcp : c = p := I.unique kic kip
      exact hcs (hcp ▸ hps)
    · rw [hik] at kic
      have hiy_t : Rd_entry_d (M := M) k y t := ⟨c, kic, hct⟩
      have hiyk_t : Rd_entry_d (M := M) k y_k t := ⟨b, kb, hbt⟩
      have hyy : y = y_k := unique_edge ft hiy_t hiyk_t
      subst hyy
      exact I.unique kic kb
  exact m.step_of_prefix_extension hl₁ hl₂ hst tx hbt hbs huniq

/-- `Step` directly on the entries of `tw.labelTower`. -/
theorem InternalRealTower.labelTower_step
    (Z : M.Models ZF)
    {w R A T x k sk n₁ n₂ : M.Domain}
    (real : Baire_d (kp_pair_l (ZF.modelsKP Z)) w R)
    {d : RQNodeData (M := M) w R A T}
    {m : InternalLabelMaps (M := M) d}
    (tw : InternalRealTower (M := M) d m x)
    (hx : M.mem x R)
    (hsk_mem : M.mem sk w)
    (hsucc : ∀ z, M.mem z sk ↔ M.mem z k ∨ z = k)
    (h₁ : Rd_entry_d (M := M) k n₁ tw.labelTower)
    (h₂ : Rd_entry_d (M := M) sk n₂ tw.labelTower) :
    Step (M := M) d.Q x n₁ n₂ := by
  obtain ⟨s, hs, hl₁⟩ := (tw.labelTower_spec k n₁).mp h₁
  obtain ⟨t, ht, hl₂⟩ := (tw.labelTower_spec sk n₂).mp h₂
  exact tw.step_succ Z real hx hsk_mem hsucc hs ht hl₁ hl₂

/-- For every `k ∈ w` and its internal successor `sk ∈ w`, the measure tower
entries `μ₁ = towerGraph(k)` and `μ₂ = towerGraph(sk)` satisfy
`Projects (M := M) μ₁ μ₂ d.p`. -/
theorem InternalRealTower.tower_projects
    (Z : M.Models ZF)
    {w R A T x k sk μ₁ μ₂ : M.Domain}
    (real : Baire_d (kp_pair_l (ZF.modelsKP Z)) w R)
    {d : RQNodeData (M := M) w R A T}
    {m : InternalLabelMaps (M := M) d}
    (tw : InternalRealTower (M := M) d m x)
    (hx : M.mem x R)
    (hsk_mem : M.mem sk w)
    (hsucc : ∀ z, M.mem z sk ↔ M.mem z k ∨ z = k)
    (hμ₁ : Rd_entry_d (M := M) k μ₁ tw.towerGraph)
    (hμ₂ : Rd_entry_d (M := M) sk μ₂ tw.towerGraph) :
    Projects (M := M) μ₁ μ₂ d.p := by
  obtain ⟨s, hs, hsm₁⟩ := (tw.tower_spec k μ₁).mp hμ₁
  obtain ⟨t, ht, htm₂⟩ := (tw.tower_spec sk μ₂).mp hμ₂
  obtain ⟨n₁, hsn₁, _⟩ := (m.measureMap_spec s μ₁).mp hsm₁
  obtain ⟨n₂, htn₂, _⟩ := (m.measureMap_spec t μ₂).mp htm₂
  let idx₁ : NodeIndex (M := M) w := ⟨n₁, (m.labelFn.bound_l hsn₁).2⟩
  let idx₂ : NodeIndex (M := M) w := ⟨n₂, (m.labelFn.bound_l htn₂).2⟩
  have eq₁ : μ₁ = d.measures idx₁ := m.measure_eq_chosen idx₁ hsn₁ hsm₁
  have eq₂ : μ₂ = d.measures idx₂ := m.measure_eq_chosen idx₂ htn₂ htm₂
  have hstep : Step (M := M) d.Q x idx₁.1 idx₂.1 :=
    tw.step_succ Z real hx hsk_mem hsucc hs ht hsn₁ htn₂
  rw [eq₁, eq₂]
  exact d.projects x hx idx₁ idx₂ hstep

/-- Exact internal ultrafilter pushforward version of `tower_projects`,
over possibly nonstandard `w`. -/
theorem InternalRealTower.tower_ed_pushforward
    (Z : M.Models ZF)
    {w R A T x k sk μ₁ μ₂ : M.Domain}
    (real : Baire_d (kp_pair_l (ZF.modelsKP Z)) w R)
    {d : RQNodeData (M := M) w R A T}
    {m : InternalLabelMaps (M := M) d}
    (tw : InternalRealTower (M := M) d m x)
    (hx : M.mem x R)
    (hsk_mem : M.mem sk w)
    (hsucc : ∀ z, M.mem z sk ↔ M.mem z k ∨ z = k)
    (hμ₁ : Rd_entry_d (M := M) k μ₁ tw.towerGraph)
    (hμ₂ : Rd_entry_d (M := M) sk μ₂ tw.towerGraph) :
    Ed_push_d d.X d.X μ₂ d.p μ₁ := by
  obtain ⟨s, _hs, hsm₁⟩ := (tw.tower_spec k μ₁).mp hμ₁
  obtain ⟨t, _ht, htm₂⟩ := (tw.tower_spec sk μ₂).mp hμ₂
  obtain ⟨n₁, hsn₁, _⟩ := (m.measureMap_spec s μ₁).mp hsm₁
  obtain ⟨n₂, htn₂, _⟩ := (m.measureMap_spec t μ₂).mp htm₂
  let idx₁ : NodeIndex (M := M) w := ⟨n₁, (m.labelFn.bound_l hsn₁).2⟩
  let idx₂ : NodeIndex (M := M) w := ⟨n₂, (m.labelFn.bound_l htn₂).2⟩
  have eq₁ : μ₁ = d.measures idx₁ := m.measure_eq_chosen idx₁ hsn₁ hsm₁
  have eq₂ : μ₂ = d.measures idx₂ := m.measure_eq_chosen idx₂ htn₂ htm₂
  have hproj := tw.tower_projects Z real hx hsk_mem hsucc hμ₁ hμ₂
  rw [eq₁, eq₂] at hproj ⊢
  exact hproj.toEdPush Z (d.good idx₁).1 (d.good idx₂).1 d.projection

end UltimateL.Sealing.Measure
