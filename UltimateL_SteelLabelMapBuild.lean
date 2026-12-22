import UltimateL_SteelLabelTower
import UltimateL_SteelExtRep

/-!
# Track 4 (Round 2): Building `InternalLabelMaps` from `Labels` and `RQNodeData`

Connects `labels_exists_of_isOmega` (from `UltimateL_SteelExtRep`) and
`RQNodeData` / `Represents` (from `UltimateL_SteelRQAdapter`) to
`InternalLabelMaps.buildRealTower`, `InternalRealTower.labelTower_step`,
`InternalRealTower.tower_projects`, and `InternalRealTower.tower_ed_pushforward`
(from `UltimateL_SteelLabelTower`).

Everything stays internal to `M` over possibly nonstandard `w`, using only
`M.Models ZF` (no external `Nat`, no standardness assumption, no new axioms).
-/

namespace UltimateL.Sealing.Measure

open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal

universe u
variable {M : Structure.{u}}

/-! ## 1. Standalone internal label map from `Labels w Q` -/

/-- The internal finite-prefix space `Pref` and inverse label map `L : Pref → w`
built solely from `Labels (M := M) w Q`. -/
structure PrefixLabelMap {w Q : M.Domain} (labels : Labels (M := M) w Q) where
  QRange : M.Domain
  qFn : Fn0_d (M := M) w QRange Q
  Pref : M.Domain
  mem_Pref : ∀ s, M.mem s Pref ↔ ∃ k, M.mem k w ∧ Fn0_d (M := M) k w s
  L : M.Domain
  labelFn : Fn0_d (M := M) Pref w L
  label_spec : ∀ s n, Rd_entry_d (M := M) s n L ↔
    M.mem s Pref ∧ Rd_entry_d (M := M) n s Q

/-- Construct the internal finite-prefix space `Pref` and unique-label inverse
map `L : Pref → w` from any `Labels (M := M) w Q` inside a ZF model `M`.
No AC is required because `labels.2.2` gives uniqueness of the label `n`. -/
theorem Labels.buildPrefixLabelMap
    (Z : M.Models ZF) {w Q : M.Domain}
    (labels : Labels (M := M) w Q) :
    Nonempty (PrefixLabelMap (M := M) labels) := by
  let I := kp_pair_l (ZF.modelsKP Z)
  obtain ⟨QRange, qFn⟩ := labels.1
  let Q' := Q
  obtainₛ Pref, hPref := ⟪s ∈ QRange | ∃ k ∈ w, fn0_sat_l(k, w, s)⟫ using I
  have mem_Pref : ∀ s, M.mem s Pref ↔ ∃ k, M.mem k w ∧ Fn0_d (M := M) k w s := by
    intro s
    constructor
    · intro hs
      exact ((hPref s).mp hs).2
    · intro hs
      obtain ⟨n, _hn, edge⟩ := (labels.2.1 s).mp hs
      exact (hPref s).mpr ⟨(qFn.bound_l edge).2, hs⟩
  obtainₛ (point) L, lFn, lLaw :=
    ⟪s ∈ Pref ↦ n ∈ w | rd_entry0_sat_l(n, s, Q')⟫ using I
  case value =>
    intro s hs
    obtain ⟨n, hn, edge⟩ := (labels.2.1 s).mp ((mem_Pref s).mp hs)
    refine ⟨n, hn, edge, ?_⟩
    intro m edge'
    exact labels.2.2 n m s edge edge'
  have labelFn : Fn0_d (M := M) Pref w L :=
    fn0_of_function_l (ZF.modelsKP Z) lFn
  have label_spec : ∀ s n, Rd_entry_d (M := M) s n L ↔
      M.mem s Pref ∧ Rd_entry_d (M := M) n s Q := by
    intro s n
    constructor
    · intro h
      exact ⟨(labelFn.bound_l h).1, ((lLaw s n).mp h).2⟩
    · rintro ⟨hs, edge⟩
      obtain ⟨m, _hm, sm⟩ := labelFn.2.1 s hs
      have hmn : m = n := labels.2.2 m n s ((lLaw s m).mp sm).2 edge
      exact hmn ▸ sm
  exact ⟨{
    QRange := QRange
    qFn := qFn
    Pref := Pref
    mem_Pref := mem_Pref
    L := L
    labelFn := labelFn
    label_spec := label_spec
  }⟩

/-- Every `IsOmega w` inside a ZF model admits both a `Labels w Q` numbering
and its internal prefix-to-label inverse map `L : Pref → w`. -/
theorem exists_prefixLabelMap_of_isOmega
    (Z : M.Models ZF) {w : M.Domain} (hw : M.IsOmega w) :
    ∃ Q, ∃ (labels : Labels (M := M) w Q),
      Nonempty (PrefixLabelMap (M := M) labels) := by
  obtain ⟨Q, labels⟩ := labels_exists_of_isOmega Z hw
  exact ⟨Q, labels, labels.buildPrefixLabelMap Z⟩

/-! ## 2. Building `InternalLabelMaps` for any `RQNodeData` / `Represents` -/

/-- Upgrade `d.labels` to a full `InternalLabelMaps d` by building `L : Pref → w`
and composing with `d.measureGraph : w → d.S` inside `M`. -/
theorem RQNodeData.buildInternalLabelMaps
    (Z : M.Models ZF) {w R A T : M.Domain}
    (d : RQNodeData (M := M) w R A T) :
    Nonempty (InternalLabelMaps (M := M) d) := by
  let I := kp_pair_l (ZF.modelsKP Z)
  obtain ⟨pm⟩ := d.labels.buildPrefixLabelMap Z
  obtain ⟨μMap, compFn, compSpec⟩ :=
    ZF.exists_compositionFunction Z I
      (fn0_function_l (ZF.modelsKP Z) pm.labelFn)
      (fn0_function_l (ZF.modelsKP Z) d.measureGraph)
  have measureMap_spec : ∀ s μ, Rd_entry_d (M := M) s μ μMap ↔
      ∃ n, Rd_entry_d (M := M) s n pm.L ∧ Rd_entry_d (M := M) n μ d.G := by
    intro s μ
    constructor
    · intro h
      exact ((compSpec s μ).mp h).2
    · rintro ⟨n, sn, nμ⟩
      exact (compSpec s μ).mpr ⟨(pm.labelFn.bound_l sn).1, n, sn, nμ⟩
  exact ⟨{
    Pref := pm.Pref
    mem_Pref := pm.mem_Pref
    L := pm.L
    labelFn := pm.labelFn
    label_spec := pm.label_spec
    μMap := μMap
    measureMapFn := fn0_of_function_l (ZF.modelsKP Z) compFn
    measureMap_spec := measureMap_spec
  }⟩

/-- Every `RQNodeData` admits an internal label map and, for each real `x ∈ R`,
an internal prefix extraction & measure tower `tw : InternalRealTower d m x`
whose consecutive entries satisfy `Step`, `Projects`, and `Ed_push_d` for all
internal `k ∈ w` and their internal successors `sk ∈ w`. -/
theorem RQNodeData.exists_realTower_of_mem
    (Z : M.Models ZF) {w R A T x : M.Domain}
    (real : Baire_d (kp_pair_l (ZF.modelsKP Z)) w R)
    (d : RQNodeData (M := M) w R A T)
    (hx : M.mem x R) :
    ∃ (m : InternalLabelMaps (M := M) d) (tw : InternalRealTower (M := M) d m x),
      (∀ k sk n₁ n₂, M.mem sk w →
        (∀ z, M.mem z sk ↔ M.mem z k ∨ z = k) →
        Rd_entry_d (M := M) k n₁ tw.labelTower →
        Rd_entry_d (M := M) sk n₂ tw.labelTower →
        Step (M := M) d.Q x n₁ n₂) ∧
      (∀ k sk μ₁ μ₂, M.mem sk w →
        (∀ z, M.mem z sk ↔ M.mem z k ∨ z = k) →
        Rd_entry_d (M := M) k μ₁ tw.towerGraph →
        Rd_entry_d (M := M) sk μ₂ tw.towerGraph →
        Projects (M := M) μ₁ μ₂ d.p ∧ Ed_push_d d.X d.X μ₂ d.p μ₁) := by
  obtain ⟨m⟩ := d.buildInternalLabelMaps Z
  obtain ⟨tw⟩ := m.buildRealTower Z real d hx
  refine ⟨m, tw, ?_, ?_⟩
  · intro k sk n₁ n₂ hsk hsucc h₁ h₂
    exact tw.labelTower_step Z real hx hsk hsucc h₁ h₂
  · intro k sk μ₁ μ₂ hsk hsucc hμ₁ hμ₂
    exact ⟨tw.tower_projects Z real hx hsk hsucc hμ₁ hμ₂,
      tw.tower_ed_pushforward Z real hx hsk hsucc hμ₁ hμ₂⟩

/-- Same extraction starting directly from `rep : Represents (M := M) w R A T`,
linking through `Represents.toRQNodeData`. -/
theorem Represents.exists_realTower_of_mem
    (Z : M.Models ZF) {w R A T x : M.Domain}
    (real : Baire_d (kp_pair_l (ZF.modelsKP Z)) w R)
    (rep : Represents (M := M) w R A T)
    (hx : M.mem x R) :
    let d := rep.toRQNodeData
    ∃ (m : InternalLabelMaps (M := M) d) (tw : InternalRealTower (M := M) d m x),
      (∀ k sk n₁ n₂, M.mem sk w →
        (∀ z, M.mem z sk ↔ M.mem z k ∨ z = k) →
        Rd_entry_d (M := M) k n₁ tw.labelTower →
        Rd_entry_d (M := M) sk n₂ tw.labelTower →
        Step (M := M) d.Q x n₁ n₂) ∧
      (∀ k sk μ₁ μ₂, M.mem sk w →
        (∀ z, M.mem z sk ↔ M.mem z k ∨ z = k) →
        Rd_entry_d (M := M) k μ₁ tw.towerGraph →
        Rd_entry_d (M := M) sk μ₂ tw.towerGraph →
        Projects (M := M) μ₁ μ₂ d.p ∧ Ed_push_d d.X d.X μ₂ d.p μ₁) :=
  rep.toRQNodeData.exists_realTower_of_mem Z real hx

end UltimateL.Sealing.Measure
