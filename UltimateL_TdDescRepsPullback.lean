import UltimateL_TdTowerBuild
import UltimateL_TdComplete
import UltimateL_SteelLabelMapBuild

/-!
# Track 4 (Final Sprint): Pullback of `Rq_desc_reps_d` to Steel `Descent`

Closes `DescRepsToSteelBridge` unconditionally inside `M` over possibly
nonstandard `ω`:

1. `pullback_drop_of_rq_drop`: pulls a single successor-step drop
   `Rq_drop_at_d k d.X θ fk fsk v` back along the internal finite-orbit slice
   `gsk : d.X → d.X^{sk}` and `Ed_push_d` to Steel's
   `Drops ν d.p (fk ∘ gk) (fsk ∘ gsk)`.
2. `step_implies_labelTower_succ`: proves that **every** `Step d.Q x n₁ n₂`
   edge in `NodeIndex ω` corresponds to a unique internal successor step
   `M.SuccessorOf sk k` along `tw.labelTower` (using only ordinal properties
   inside `M`, valid for nonstandard `ω`).
3. `desc_reps_to_steel_descent`: given `desc : Rq_desc_reps_d ω d.X θ N S F`
   on the orbit-pushforward tower `N` (with `stepLaw` from
   `internal_orbit_family_exists`), builds one internal function graph
   `H : ω → (d.X → θ)` sending `tw.labelTower(k) ↦ f_k ∘ g_k` (and off-branch
   labels to a constant function `d.X → θ`), yielding a Steel `Descent` witness.
4. `descRepsToSteelBridge_of_orbit_tower`: instantiates
   `DescRepsToSteelBridge` from `UltimateL_TdComplete.lean`.
5. `rq_thread_complete_of_mem_A_unconditional`: derives the exact `complete`
   threading condition `Rq_thread_complete_d ω d.X N` of
   `Td_measured_projection_d` directly from `M.mem x A` via
   `RQNodeData.mem_iff_no_descent`.
-/

namespace UltimateL.Sealing.Measure

open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal

universe u
variable {M : Structure.{u}}

section Pullback

variable (Z : M.Models ZF)
include Z
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-! ## 1. One-step pullback of `Rq_drop_at_d` along the internal orbit map -/

/-- Pull a measure-one `Rq_drop_at_d` witness at a successor step `k ↦ sk` back
along the internal finite-orbit map `gsk` and the pushforward equation
`Ed_push_d` to Steel's `Drops` predicate on `d.X`. -/
theorem pullback_drop_of_rq_drop
    {X p θ k sk Xk Xsk gk gsk fk fsk hk hsk ν U B : M.Domain}
    (short : Rq_words_d k X Xk) (long : Rq_words_d sk X Xsk)
    (hgk : Fn0_d (M := M) X Xk gk)
    (hgsk : Fn0_d (M := M) X Xsk gsk)
    (stepLaw : ∀ a s, Rd_entry_d (M := M) a s gsk ↔
      M.mem a X ∧ ∃ y r,
        Rd_entry_d (M := M) a y p ∧
        Rd_entry_d (M := M) y r gk ∧
        OrbitSnoc_d (ZF.modelsKP Z) k r a s)
    (hfk : Fn0_d (M := M) Xk θ fk)
    (hfsk : Fn0_d (M := M) Xsk θ fsk)
    (hhk : Cp0_d (M := M) X Xk θ gk fk hk)
    (hhsk : Cp0_d (M := M) X Xsk θ gsk fsk hsk)
    (hpush : Ed_push_d X Xsk ν gsk U)
    (hB : M.mem B U)
    (hdrop : ∀ v, M.mem v B → Rq_drop_at_d k X θ fk fsk v) :
    Drops (M := M) ν p hk hsk := by
  let kp := ZF.modelsKP Z
  obtain ⟨_, L, hL, hpull⟩ := (hpush B).mp hB
  refine ⟨L, hL, fun a ha => ?_⟩
  obtain ⟨haX, v, hvB, hav⟩ := (hpull a).mp ha
  obtain ⟨u, hu_fn, huv, α, _hα, β, _hβ, huα, hvβ, hβα⟩ := hdrop v hvB
  obtain ⟨_, y, r, hay, hyr, hsnoc⟩ := (stepLaw a v).mp hav
  have hr_fn : Fn0_d (M := M) k X r := (short r).mp (hgk.bound_l hyr).2
  have hv_fn : Fn0_d (M := M) sk X v := (long v).mp (hgsk.bound_l hav).2
  -- Uniqueness of the length-`k` subfunction of `v`: `u = r`.
  have hur : u = r := by
    apply Z.1.eq_of_same_members
    intro q
    constructor
    · intro hq
      obtain ⟨i, z, hiq⟩ := (fn0_function_l kp hu_fn).1.1 q hq
      have hik : M.mem i k := (hu_fn.bound_l ⟨q, hiq, hq⟩).1
      obtain ⟨z', _, hiz'⟩ := hr_fn.2.1 i hik
      have hv_iz : Rd_entry_d (M := M) i z v := ⟨q, hiq, huv q hq⟩
      have hv_iz' : Rd_entry_d (M := M) i z' v := (hsnoc.1 i z').mpr (Or.inl hiz')
      have zz' : z = z' := unique_edge hv_fn hv_iz hv_iz'
      obtain ⟨q', hq'i, hq'r⟩ := hiz'
      have qq' : q = q' := I.unique hiq (zz' ▸ hq'i)
      exact qq' ▸ hq'r
    · intro hq
      obtain ⟨i, z, hiq⟩ := (fn0_function_l kp hr_fn).1.1 q hq
      have hik : M.mem i k := (hr_fn.bound_l ⟨q, hiq, hq⟩).1
      obtain ⟨z', _, hiz'⟩ := hu_fn.2.1 i hik
      have hv_iz : Rd_entry_d (M := M) i z v := (hsnoc.1 i z).mpr (Or.inl ⟨q, hiq, hq⟩)
      obtain ⟨q', hq'i, hq'u⟩ := hiz'
      have hv_iz' : Rd_entry_d (M := M) i z' v := ⟨q', hq'i, huv q' hq'u⟩
      have zz' : z = z' := unique_edge hv_fn hv_iz hv_iz'
      have qq' : q = q' := I.unique hiq (zz' ▸ hq'i)
      exact qq' ▸ hq'u
  subst u
  have hyα : Rd_entry_d (M := M) y α hk := (hhk.value_l hgk hfk hyr).mpr huα
  have haβ : Rd_entry_d (M := M) a β hsk := (hhsk.value_l hgsk hfsk hav).mpr hvβ
  exact ⟨y, α, β, hay, hyα, haβ, hβα⟩

/-! ## 2. Every `Step` edge in `NodeIndex ω` lies on `tw.labelTower` -/

/-- Any `Step d.Q x n₁ n₂` edge between labels in `ω` corresponds to a
unique internal successor step `M.SuccessorOf sk k` on `tw.labelTower`. -/
theorem step_implies_labelTower_succ
    {ω R A T x n₁ n₂ : M.Domain}
    (hw : M.IsOmega ω)
    {d : RQNodeData (M := M) ω R A T}
    {m : InternalLabelMaps (M := M) d}
    (tw : InternalRealTower (M := M) d m x)
    (hstep : Step (M := M) d.Q x n₁ n₂) :
    ∃ k sk, M.mem k ω ∧ M.mem sk ω ∧ M.SuccessorOf sk k ∧
      Rd_entry_d (M := M) k n₁ tw.labelTower ∧
      Rd_entry_d (M := M) sk n₂ tw.labelTower := by
  let kp := ZF.modelsKP Z
  obtain ⟨s, t, hn₁s, hn₂t, hst, htx, b, hbt, hbs, huniq⟩ := hstep
  have hsPref : M.mem s m.Pref := (m.mem_Pref s).mpr ?_
  · have htPref : M.mem t m.Pref := (m.mem_Pref t).mpr ?_
    · obtain ⟨k, hkω, fs⟩ := (m.mem_Pref s).mp hsPref
      obtain ⟨sk, hskω, ft⟩ := (m.mem_Pref t).mp htPref
      have hsx : M.MemberSubset s x := fun z hz => htx z (hst z hz)
      have hks : Rd_entry_d (M := M) k s tw.prefixGraph :=
        (tw.prefix_spec k s).mpr ⟨hkω, fs, hsx⟩
      have hskt : Rd_entry_d (M := M) sk t tw.prefixGraph :=
        (tw.prefix_spec sk t).mpr ⟨hskω, ft, htx⟩
      have hsn₁ : Rd_entry_d (M := M) s n₁ m.L :=
        (m.label_spec s n₁).mpr ⟨hsPref, hn₁s⟩
      have htn₂ : Rd_entry_d (M := M) t n₂ m.L :=
        (m.label_spec t n₂).mpr ⟨htPref, hn₂t⟩
      have hkn₁ : Rd_entry_d (M := M) k n₁ tw.labelTower :=
        (tw.labelTower_spec k n₁).mpr ⟨s, hks, hsn₁⟩
      have hskn₂ : Rd_entry_d (M := M) sk n₂ tw.labelTower :=
        (tw.labelTower_spec sk n₂).mpr ⟨t, hskt, htn₂⟩
      -- Show `M.SuccessorOf sk k` from `s ⊆ t` and `t \ s = {b}`.
      obtain ⟨i₀, hi₀, y₀, _hy₀, kib⟩ := ft.1 b hbt
      have hi₀_not_k : ¬ M.mem i₀ k := by
        intro hi₀k
        obtain ⟨y₁, _hy₁, p, kip, hps⟩ := fs.2.1 i₀ hi₀k
        have hiy₁_t : Rd_entry_d (M := M) i₀ y₁ t := ⟨p, kip, hst p hps⟩
        have hiy₀_t : Rd_entry_d (M := M) i₀ y₀ t := ⟨b, kib, hbt⟩
        have hy : y₁ = y₀ := unique_edge ft hiy₁_t hiy₀_t
        subst hy
        exact hbs (I.unique kib kip ▸ hps)
      have hk_sub_sk : M.MemberSubset k sk := by
        intro j hj
        obtain ⟨y, _hy, p, kjp, hps⟩ := fs.2.1 j hj
        exact (ft.bound_l ⟨p, kjp, hst p hps⟩).1
      have hsk_split : ∀ j, M.mem j sk → M.mem j k ∨ j = i₀ := by
        intro j hj
        obtain ⟨y, _hy, p, kjp, hpt⟩ := ft.2.1 j hj
        by_cases hps : M.mem p s
        · exact Or.inl (fs.bound_l ⟨p, kjp, hps⟩).1
        · have hpb : p = b := huniq p hpt hps
          exact Or.inr (I.injective (hpb ▸ kjp) kib).1
      have hi₀_eq_k : i₀ = k := by
        have oω := hw.isOrdinal kp
        have ok : M.IsOrdinal k := oω.mem hkω
        have oi₀ : M.IsOrdinal i₀ := (oω.mem hskω).mem hi₀
        rcases ok.trichotomy Z.1 oi₀ (KP.difference_exists_d kp)
            (KP.intersection_exists_d kp k i₀) with heq | hlt | hgt
        · exact (Z.1.eq_of_same_members k i₀ heq).symm
        · -- If `k ∈ i₀`, then `k ∈ sk` (by transitivity of `sk`), and since
          -- `k ≠ i₀` we get `k ∈ k`, contradicting irreflexivity.
          have hk_sk : M.mem k sk := (oω.mem hskω).transitive.memberSubset hi₀ k hlt
          rcases hsk_split k hk_sk with hkk | hki₀
          · exact False.elim (KP.mem_irrefl_d kp k hkk)
          · exact hki₀.symm
        · exact False.elim (hi₀_not_k hgt)
      have hsucc : M.SuccessorOf sk k := by
        intro j
        constructor
        · intro hj
          rcases hsk_split j hj with hjk | hji₀
          · exact Or.inl hjk
          · exact Or.inr (fun z => (hji₀.trans hi₀_eq_k) ▸ Iff.rfl)
        · rintro (hjk | hjeq)
          · exact hk_sub_sk j hjk
          · have : j = i₀ := (Z.1.eq_of_same_members j k hjeq).trans hi₀_eq_k.symm
            exact this ▸ hi₀
      exact ⟨k, sk, hkω, hskω, hsucc, hkn₁, hskn₂⟩
    · exact (d.labels.2.1 t).mpr ⟨n₂, (by
        obtain ⟨_, qFn⟩ := d.labels.1; exact (qFn.bound_l hn₂t).1), hn₂t⟩
  · exact (d.labels.2.1 s).mpr ⟨n₁, (by
      obtain ⟨_, qFn⟩ := d.labels.1; exact (qFn.bound_l hn₁s).1), hn₁s⟩

/-! ## 3. Building the global Steel `Descent` witness from `Rq_desc_reps_d` -/

/-- Specification of the pulled-back function `h` at label `n ∈ ω`:
if `n = tw.labelTower(k)` for some `k ∈ ω`, then `h = f_k ∘ g_k`;
otherwise `h` is the constant default function `c₀ : d.X → θ`. -/
private set_predicate PullbackRow_d / pullbackRow_m (ω X θ W L F c₀ n h) in M
    using (ZF.modelsKP Z).1, (kp_pair_l (ZF.modelsKP Z)) :=
  ⟪(∃ k ∈ ω, rd_entry0_sat_l(k, n, L) ∧
      ∃ g f Xk, IsOrbitSlice_d(X, W, k, g) ∧
        rd_entry0_sat_l(k, f, F) ∧
        (∀ u, u ∈ Xk ↔ fn0_sat_l(k, X, u)) ∧
        Cp0_d(X, Xk, θ, g, f, h)) ∨
    ((¬ ∃ k ∈ ω, rd_entry0_sat_l(k, n, L)) ∧
      Formula.satisfies_extensionalEq_iff_eq(h, c₀))⟫

/-- Uniqueness of the `k ∈ ω` index along `tw.labelTower` (since `Q(n)` is a
function with a unique domain `k`). -/
private theorem labelTower_injective
    {ω R A T x k₁ k₂ n : M.Domain}
    {d : RQNodeData (M := M) ω R A T}
    {m : InternalLabelMaps (M := M) d}
    (tw : InternalRealTower (M := M) d m x)
    (h₁ : Rd_entry_d (M := M) k₁ n tw.labelTower)
    (h₂ : Rd_entry_d (M := M) k₂ n tw.labelTower) :
    k₁ = k₂ := by
  let kp := ZF.modelsKP Z
  obtain ⟨s₁, hk₁s₁, hs₁n⟩ := (tw.labelTower_spec k₁ n).mp h₁
  obtain ⟨s₂, hk₂s₂, hs₂n⟩ := (tw.labelTower_spec k₂ n).mp h₂
  have hns₁ : Rd_entry_d (M := M) n s₁ d.Q := ((m.label_spec s₁ n).mp hs₁n).2
  have hns₂ : Rd_entry_d (M := M) n s₂ d.Q := ((m.label_spec s₂ n).mp hs₂n).2
  obtain ⟨_, qFn⟩ := d.labels.1
  have hs : s₁ = s₂ := unique_edge qFn hns₁ hns₂
  subst s₂
  obtain ⟨hk₁, fs₁, _⟩ := (tw.prefix_spec k₁ s₁).mp hk₁s₁
  obtain ⟨hk₂, fs₂, _⟩ := (tw.prefix_spec k₂ s₁).mp hk₂s₂
  apply Z.1.eq_of_same_members
  intro i
  constructor
  · intro hi
    obtain ⟨y, _, hiy⟩ := fs₁.2.1 i hi
    exact (fs₂.bound_l hiy).1
  · intro hi
    obtain ⟨y, _, hiy⟩ := fs₂.2.1 i hi
    exact (fs₁.bound_l hiy).1

/-- Full pullback: from any `Rq_desc_reps_d ω d.X θ N S_desc F` on the
orbit-pushforward tower `N` built with `W` satisfying `stepLaw`, construct an
internal Steel `Descent` witness over `NodeIndex (M := M) ω`. -/
theorem desc_reps_to_steel_descent
    {ω R A T x θ W N S_desc F : M.Domain}
    (hw : M.IsOmega ω)
    (oθ : M.IsOrdinal θ)
    {d : RQNodeData (M := M) ω R A T}
    {m : InternalLabelMaps (M := M) d}
    (tw : InternalRealTower (M := M) d m x)
    (hWseq : M.IsSequenceOfLength I W ω)
    (hslice : ∀ k, M.mem k ω → ∃ g, IsOrbitSlice_d d.X W k g)
    (stepLaw : ∀ k sk gk gsk,
      M.mem k ω → M.mem sk ω → M.SuccessorOf sk k →
      IsOrbitSlice_d d.X W k gk → IsOrbitSlice_d d.X W sk gsk →
      ∀ a s, Rd_entry_d (M := M) a s gsk ↔
        M.mem a d.X ∧ ∃ y r,
          Rd_entry_d (M := M) a y d.p ∧
          Rd_entry_d (M := M) y r gk ∧
          OrbitSnoc_d (ZF.modelsKP Z) k r a s)
    (hN_spec : ∀ k U, Rd_entry_d (M := M) k U N ↔
      ∃ label Xk g ν,
        M.mem k ω ∧
        Rd_entry_d (M := M) k label tw.labelTower ∧
        IsOrbitSlice_d d.X W k g ∧
        (∀ u, M.mem u Xk ↔ Fn0_d k d.X u) ∧
        Rd_entry_d (M := M) label ν d.G ∧
        Ed_push_d d.X Xk ν g U)
    (desc : Rq_desc_reps_d ω d.X θ N S_desc F) :
    Descent (M := M) ω d.X
      (fun n : NodeIndex (M := M) ω => n.1) d.measures
      (fun n m => Step (M := M) d.Q x n.1 m.1)
      (fun _ _ => d.p) := by
  let kp := ZF.modelsKP Z
  -- Obtain a default ordinal `z₀ ∈ θ` from `desc` at `0 ∈ ω`.
  obtain ⟨e0, _he0, he0ω⟩ := hw.1.1
  obtain ⟨f0, _, hf0⟩ := desc.function.2.1 e0 he0ω
  obtain ⟨X0, hX0, ff0⟩ := desc.words e0 f0 hf0
  have emp_fn : Fn0_d e0 d.X e0 :=
    ⟨fun q hq => (_he0 q hq).elim, fun i hi => (_he0 i hi).elim, fun i hi => (_he0 i hi).elim⟩
  obtain ⟨z0, hz0, _⟩ := ff0.2.1 e0 ((hX0 e0).mpr emp_fn)
  -- Build the function space `Fθ = θ^{d.X}` and the constant default function `c₀`.
  obtain ⟨Fθ, hFθ⟩ := ZF.exists_functionSpace Z I d.X θ
  let X := d.X
  let L := tw.labelTower
  obtainₛ (point) c0, hc0_fn, _hc0_law :=
    ⟪a ∈ X ↦ z ∈ θ | z = z0⟫ using I
  have hc0_mem : M.mem c0 Fθ := (hFθ c0).mpr hc0_fn
  -- Build the single internal pullback graph `H : ω → Fθ`.
  obtainₛ (point) H, hH_fn, hH_law :=
    ⟪n ∈ ω ↦ h ∈ Fθ | PullbackRow_d(ω, X, θ, W, L, F, c0, n, h)⟫ using I
  case value =>
    intro n _hn
    by_cases hhit : ∃ k, M.mem k ω ∧ Rd_entry_d (M := M) k n L
    · obtain ⟨k, hkω, hkn⟩ := hhit
      obtain ⟨gk, hgk_sl⟩ := hslice k hkω
      obtain ⟨Xk, hXk_raw, hgk_fn⟩ := hgk_sl.2
      obtain ⟨fk, _, hkfk⟩ := desc.function.2.1 k hkω
      obtain ⟨Xk', hXk'_raw, hfk_fn⟩ := desc.words k fk hkfk
      have hXeq : Xk' = Xk := Z.1.eq_of_same_members Xk' Xk fun u =>
        (hXk'_raw u).trans (hXk_raw u).symm
      subst Xk'
      obtain ⟨h, hh_comp⟩ := cp0_exists_l kp hgk_fn hfk_fn
      have hh_mem : M.mem h Fθ := (hFθ h).mpr (fn0_function_l kp hh_comp.1)
      refine ⟨h, hh_mem, Or.inl ⟨k, hkω, hkn, gk, fk, Xk, hgk_sl, hkfk, hXk_raw, hh_comp⟩, ?_⟩
      rintro h' (⟨k', hk'ω, hk'n, gk', fk', Xk'', hgk'_sl, hk'fk', hXk''_raw, hh'_comp⟩ | ⟨hno, _⟩)
      · have hkeq : k' = k := labelTower_injective Z tw hk'n hkn
        subst k'
        have hgeq : gk' = gk := hWseq.2.1.2 k gk' gk hgk'_sl.1 hgk_sl.1
        subst gk'
        have hfeq : fk' = fk := unique_edge desc.function hk'fk' hkfk
        subst fk'
        have hXeq' : Xk'' = Xk := Z.1.eq_of_same_members Xk'' Xk fun u =>
          (hXk''_raw u).trans (hXk_raw u).symm
        subst Xk''
        exact cp0_unique_l Z.1 hgk_fn hfk_fn hh_comp hh'_comp
      · exact False.elim (hno ⟨k, hkω, hkn⟩)
    · refine ⟨c0, hc0_mem, Or.inr ⟨hhit, rfl⟩, ?_⟩
      rintro h' (⟨k', hk'ω, hk'n, _⟩ | ⟨_, heq⟩)
      · exact False.elim (hhit ⟨k', hk'ω, hk'n⟩)
      · exact heq.symm
  have hH0 : Fn0_d (M := M) ω Fθ H := fn0_of_function_l kp hH_fn
  let f : NodeIndex (M := M) ω → M.Domain := chosenMeasure hH0
  have f_edge : ∀ idx : NodeIndex (M := M) ω, Rd_entry_d (M := M) idx.1 (f idx) H :=
    fun idx => chosenMeasure_edge hH0 idx
  have f_fn0 : ∀ idx : NodeIndex (M := M) ω, Fn0_d (M := M) d.X θ (f idx) :=
    fun idx => fn0_of_function_l kp ((hFθ (f idx)).mp (hH0.bound_l (f_edge idx)).2)
  refine ⟨θ, f, oθ, ⟨Fθ, H, hH0, f_edge⟩, f_fn0, ?_⟩
  intro idx₁ idx₂ hstep
  obtain ⟨k, sk, hkω, hskω, hsucc, hkn₁, hskn₂⟩ :=
    step_implies_labelTower_succ Z hw tw hstep
  have hrow₁ := ((hH_law idx₁.1 (f idx₁)).mp (f_edge idx₁)).2
  have hrow₂ := ((hH_law idx₂.1 (f idx₂)).mp (f_edge idx₂)).2
  rcases hrow₁ with ⟨k₁, _hk₁ω, hk₁n₁, gk, fk, Xk, hgk_sl, hk₁fk, hXk_raw, hh₁_comp⟩ | ⟨hno₁, _⟩
  · rcases hrow₂ with ⟨k₂, _hk₂ω, hk₂n₂, gsk, fsk, Xsk, hgsk_sl, hk₂fsk, hXsk_raw, hh₂_comp⟩ | ⟨hno₂, _⟩
    · have hk₁eq : k₁ = k := labelTower_injective Z tw hk₁n₁ hkn₁
      have hk₂eq : k₂ = sk := labelTower_injective Z tw hk₂n₂ hskn₂
      subst k₁ k₂
      have hshort : Rq_words_d k d.X Xk :=
        (rq_words_l Z).mpr fun u => (hXk_raw u).trans ⟨fn0_function_l kp, fn0_of_function_l kp⟩
      have hlong : Rq_words_d sk d.X Xsk :=
        (rq_words_l Z).mpr fun u => (hXsk_raw u).trans ⟨fn0_function_l kp, fn0_of_function_l kp⟩
      obtain ⟨Xk0, hXk0_raw, hgk_fn⟩ := hgk_sl.2
      have hXk0eq : Xk0 = Xk := Z.1.eq_of_same_members Xk0 Xk fun u =>
        (hXk0_raw u).trans (hXk_raw u).symm
      subst Xk0
      obtain ⟨Xsk0, hXsk0_raw, hgsk_fn⟩ := hgsk_sl.2
      have hXsk0eq : Xsk0 = Xsk := Z.1.eq_of_same_members Xsk0 Xsk fun u =>
        (hXsk0_raw u).trans (hXsk_raw u).symm
      subst Xsk0
      obtain ⟨Xk', hXk'_raw, hfk_fn⟩ := desc.words k fk hk₁fk
      have hXkeq : Xk' = Xk := Z.1.eq_of_same_members Xk' Xk fun u =>
        (hXk'_raw u).trans (hXk_raw u).symm
      subst Xk'
      obtain ⟨Xsk', hXsk'_raw, hfsk_fn⟩ := desc.words sk fsk hk₂fsk
      have hXskeq : Xsk' = Xsk := Z.1.eq_of_same_members Xsk' Xsk fun u =>
        (hXsk'_raw u).trans (hXsk_raw u).symm
      subst Xsk'
      obtain ⟨U, B, hskU, hBU, hdrop⟩ := desc.drop k sk fk fsk hsucc hk₁fk hk₂fsk
      obtain ⟨lbl, Xsk'', gsk', ν, _hskω', hsklbl, hgsk'_sl, hXsk''_raw, hlblν, hpush⟩ :=
        (hN_spec sk U).mp hskU
      have hlbl_eq : lbl = idx₂.1 := unique_edge tw.labelTowerFn hsklbl hskn₂
      subst lbl
      have hν_eq : ν = d.measures idx₂ := unique_edge d.measureGraph hlblν (d.measureRows idx₂)
      subst ν
      have hg_eq : gsk' = gsk := hWseq.2.1.2 sk gsk' gsk hgsk'_sl.1 hgsk_sl.1
      subst gsk'
      have hX_eq : Xsk'' = Xsk := Z.1.eq_of_same_members Xsk'' Xsk fun u =>
        (hXsk''_raw u).trans (hXsk_raw u).symm
      subst Xsk''
      exact pullback_drop_of_rq_drop Z hshort hlong hgk_fn hgsk_fn
        (stepLaw k sk gk gsk hkω hskω hsucc hgk_sl hgsk_sl)
        hfk_fn hfsk_fn hh₁_comp hh₂_comp hpush hBU hdrop
    · exact False.elim (hno₂ ⟨sk, hskω, hskn₂⟩)
  · exact False.elim (hno₁ ⟨k, hkω, hkn₁⟩)

/-! ## 4. Unconditional `DescRepsToSteelBridge` and `Rq_thread_complete_d` from `M.mem x A` -/

/-- Instantiate `DescRepsToSteelBridge` directly from the internal orbit tower. -/
theorem descRepsToSteelBridge_of_orbit_tower
    {ω R A T x θ W N : M.Domain}
    (hw : M.IsOmega ω)
    (oθ : M.IsOrdinal θ)
    {d : RQNodeData (M := M) ω R A T}
    {m : InternalLabelMaps (M := M) d}
    (tw : InternalRealTower (M := M) d m x)
    (hWseq : M.IsSequenceOfLength I W ω)
    (hslice : ∀ k, M.mem k ω → ∃ g, IsOrbitSlice_d d.X W k g)
    (stepLaw : ∀ k sk gk gsk,
      M.mem k ω → M.mem sk ω → M.SuccessorOf sk k →
      IsOrbitSlice_d d.X W k gk → IsOrbitSlice_d d.X W sk gsk →
      ∀ a s, Rd_entry_d (M := M) a s gsk ↔
        M.mem a d.X ∧ ∃ y r,
          Rd_entry_d (M := M) a y d.p ∧
          Rd_entry_d (M := M) y r gk ∧
          OrbitSnoc_d (ZF.modelsKP Z) k r a s)
    (hN_spec : ∀ k U, Rd_entry_d (M := M) k U N ↔
      ∃ label Xk g ν,
        M.mem k ω ∧
        Rd_entry_d (M := M) k label tw.labelTower ∧
        IsOrbitSlice_d d.X W k g ∧
        (∀ u, M.mem u Xk ↔ Fn0_d k d.X u) ∧
        Rd_entry_d (M := M) label ν d.G ∧
        Ed_push_d d.X Xk ν g U) :
    DescRepsToSteelBridge (M := M) (ω := ω) (P := d.X) (θ := θ) (N := N) d x :=
  ⟨fun ⟨_S, _F, desc⟩ =>
    desc_reps_to_steel_descent Z hw oθ tw hWseq hslice stepLaw hN_spec desc⟩

/-- Direct corollary: `M.mem x A` yields the exact `complete` threading
condition `Rq_thread_complete_d ω d.X N` of `Td_measured_projection_d` without
any external bridge hypothesis. -/
theorem rq_thread_complete_of_mem_A_pullback
    (CM : M.Models ZFC)
    {ω R A T H θ U_t W N x : M.Domain}
    {d : RQNodeData (M := M) ω R A T}
    {m : InternalLabelMaps (M := M) d}
    (hw : M.IsOmega ω)
    (space : Fseq_space_d I ω d.X H)
    (oθ : M.IsOrdinal θ)
    (size : ¬ M.CardinalLessOrEqual I θ H)
    (tower : Rq_measure_tower_d ω d.X U_t N)
    (tw : InternalRealTower (M := M) d m x)
    (hWseq : M.IsSequenceOfLength I W ω)
    (hslice : ∀ k, M.mem k ω → ∃ g, IsOrbitSlice_d d.X W k g)
    (stepLaw : ∀ k sk gk gsk,
      M.mem k ω → M.mem sk ω → M.SuccessorOf sk k →
      IsOrbitSlice_d d.X W k gk → IsOrbitSlice_d d.X W sk gsk →
      ∀ a s, Rd_entry_d (M := M) a s gsk ↔
        M.mem a d.X ∧ ∃ y r,
          Rd_entry_d (M := M) a y d.p ∧
          Rd_entry_d (M := M) y r gk ∧
          OrbitSnoc_d (ZF.modelsKP Z) k r a s)
    (hN_spec : ∀ k U, Rd_entry_d (M := M) k U N ↔
      ∃ label Xk g ν,
        M.mem k ω ∧
        Rd_entry_d (M := M) k label tw.labelTower ∧
        IsOrbitSlice_d d.X W k g ∧
        (∀ u, M.mem u Xk ↔ Fn0_d k d.X u) ∧
        Rd_entry_d (M := M) label ν d.G ∧
        Ed_push_d d.X Xk ν g U)
    (hx : M.mem x R)
    (hA : M.mem x A) :
    Rq_thread_complete_d ω d.X N :=
  rq_thread_complete_of_mem_A Z CM hw space oθ size tower d
    (descRepsToSteelBridge_of_orbit_tower Z hw oθ tw hWseq hslice stepLaw hN_spec)
    hx hA

end Pullback

end UltimateL.Sealing.Measure
