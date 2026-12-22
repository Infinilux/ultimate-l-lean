import UltimateL_SteelCriterion
import UltimateL_Intro_Basis

/-!
# Pushforward completeness, tagged-layer support, and tower `Labels`

Structural ingredients for `ExtensionRepresentation` (independent of `GroundSound`):
1. `completeOn_pushforward`: direct pushforward stability of `CompleteOn T` for
   arbitrary index sets `T`.
2. `projects_of_intertwine`: transfer of `Projects` from a pair of measures on
   separate levels to their pushforwards on a common support `X`.
3. `tagged_layer_support_exists`: construction inside `M` (over possibly
   nonstandard `w`) of `X = ⋃_{k ∈ w} ({k} × Z₀^k)` and the prefix-restriction
   self-map `p : X → X` (`Fn0_d (M := M) X X p`).
4. `labels_exists_of_isOmega` / `labels_exists_in_tower`: internal bijection
   `w ≃ w^{<ω}` via `ZF.fseq_space_exists_l`, `gs_number_exists_l`, and
   `ZF.equinumerous_of_cardinalLessOrEqual`.
5. `normalized_of_leveled_system`: conditional assembly into `Normalized`.
-/

namespace UltimateL.Sealing.Measure
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro

universe u
variable {M : Structure.{u}}

/-! ## 1. Direct pushforward stability of `CompleteOn` -/

/-- `CompleteOn T μ` is preserved directly by pushforward along any
internal function `f : Y → X`. -/
theorem completeOn_pushforward (Z : M.Models ZF) {T Y X μ ν f : M.Domain}
    (filterμ : FilterZF.IsFilter_d (ℳ := M) Y μ)
    (closed : CompleteOn (M := M) T μ)
    (fn : Fn0_d (M := M) Y X f)
    (push : ∀ A, M.mem A ν ↔
      M.MemberSubset A X ∧ ∃ B, M.mem B μ ∧
        ∀ y, M.mem y B ↔ M.mem y Y ∧ ∃ x, M.mem x A ∧ Rd_entry_d (M := M) y x f) :
    CompleteOn (M := M) T ν := by
  let I := kp_pair_l (ZF.modelsKP Z)
  intro F hF
  obtainₛ (point) G, hg, lawG := ⟪i ∈ T ↦ B ∈ μ |
    ∃ A, rd_entry0_sat_l(i, A, F) ∧
      ∀ y, y ∈ B ↔ y ∈ Y ∧ ∃ x ∈ A, rd_entry0_sat_l(y, x, f)⟫ using I
  case value =>
    intro i hi
    obtain ⟨A, hA, ia⟩ := hF.2.1 i hi
    obtain ⟨_, B, hB, readB⟩ := (push A).mp hA
    refine ⟨B, hB, ⟨A, ia, readB⟩, ?_⟩
    rintro C ⟨A', ia', readC⟩
    have eqA : A' = A := unique_edge hF ia' ia
    subst A'
    exact Z.1.eq_of_same_members _ _ (fun y => (readB y).trans (readC y).symm)
  obtain ⟨B₀, hB₀, subB₀⟩ := closed G (fn0_of_function_l (ZF.modelsKP Z) hg)
  obtainₛ A₀, hA₀ := ⟪x ∈ X | ∀ i ∈ T, ∀ A, rd_entry0_sat_l(i, A, F) → x ∈ A⟫ using I
  have subA₀X : M.MemberSubset A₀ X := fun x hx => ((hA₀ x).mp hx).1
  obtainₛ B₁, hB₁ := ⟪y ∈ Y | ∃ x ∈ A₀, rd_entry0_sat_l(y, x, f)⟫ using I
  have subB₀B₁ : M.MemberSubset B₀ B₁ := by
    intro y hy
    have hyY : M.mem y Y := filterμ.1 B₀ hB₀ y hy
    obtain ⟨x, hxX, yx⟩ := fn.2.1 y hyY
    refine (hB₁ y).mpr ⟨hyY, x, (hA₀ x).mpr ⟨hxX, ?_⟩, yx⟩
    intro i hi A ia
    obtain ⟨B, _, iB⟩ := hg.2.2 i hi
    have hyB : M.mem y B := subB₀ i B iB y hy
    obtain ⟨A', ia', readB⟩ := ((lawG i B).mp iB).2
    have eqA : A' = A := unique_edge hF ia' ia
    subst A'
    obtain ⟨_, x', hx'A, yx'⟩ := (readB y).mp hyB
    exact (unique_edge fn yx yx') ▸ hx'A
  have subB₁Y : M.MemberSubset B₁ Y := fun y hy => ((hB₁ y).mp hy).1
  have memB₁ : M.mem B₁ μ := filterμ.2.2.1 B₀ B₁ hB₀ subB₀B₁ subB₁Y
  have memA₀ : M.mem A₀ ν := (push A₀).mpr ⟨subA₀X, B₁, memB₁, hB₁⟩
  refine ⟨A₀, memA₀, fun i A ia x hx => ?_⟩
  exact ((hA₀ x).mp hx).2 i (hF.bound_l ia).1 A ia

/-! ## 2. Transfer of `Projects` across tagged-layer embeddings -/

/-- Transfer a one-step measure-one projection relation from `(μ, ρ)` on
separate levels `(A, B)` to their pushforwards `(ν, σ)` on a common support `X`. -/
theorem projects_of_intertwine {μ ρ ν σ q p ιA ιB : M.Domain}
    (proj : Projects (M := M) μ ρ q)
    (comm : ∀ b a, Rd_entry_d (M := M) b a q →
      ∀ xb xa, Rd_entry_d (M := M) b xb ιB → Rd_entry_d (M := M) a xa ιA →
        Rd_entry_d (M := M) xb xa p)
    (pushA : ∀ S, M.mem S ν → ∃ S', M.mem S' μ ∧
      ∀ a, M.mem a S' → ∃ xa, M.mem xa S ∧ Rd_entry_d (M := M) a xa ιA)
    (pushB : ∀ L', M.mem L' ρ → ∃ L, M.mem L σ ∧
      ∀ xb, M.mem xb L → ∃ b, M.mem b L' ∧ Rd_entry_d (M := M) b xb ιB) :
    Projects (M := M) ν σ p := by
  intro S hS
  obtain ⟨S', hS', readA⟩ := pushA S hS
  obtain ⟨L', hL', hit⟩ := proj S' hS'
  obtain ⟨L, hL, readB⟩ := pushB L' hL'
  refine ⟨L, hL, fun xb hxb => ?_⟩
  obtain ⟨b, hb, xbb⟩ := readB xb hxb
  obtain ⟨a, ha, ba⟩ := hit b hb
  obtain ⟨xa, hxa, axa⟩ := readA a ha
  exact ⟨xa, hxa, comm b a ba xb xa xbb axa⟩

/-! ## 3. Ground tagged-layer support `(X, p)` over possibly nonstandard `w` -/

/-- Construct inside any ZF model `M` (with possibly nonstandard `w`) the
disjoint tagged union `X = ⋃_{k ∈ w} ({k} × Z₀^k)` and the ground
prefix-restriction self-map `p : X → X`. -/
theorem tagged_layer_support_exists (Z : M.Models ZF) {w Z₀ : M.Domain}
    (hw : M.IsOmega w) :
    ∃ S X p,
      Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) w Z₀ S ∧
      (∀ z, M.mem z X ↔ ∃ k s, M.mem k w ∧ Fn0_d (M := M) k Z₀ s ∧ KPair_d M z k s) ∧
      Fn0_d (M := M) X X p ∧
      (∀ k s m t z z', M.mem k w → M.mem m w →
        (∀ a, M.mem a k ↔ M.mem a m ∨ a = m) →
        Fn0_d (M := M) k Z₀ s → Fn0_d (M := M) m Z₀ t →
        (∀ a, M.mem a m → ∀ y, Rd_entry_d (M := M) a y t ↔ Rd_entry_d (M := M) a y s) →
        KPair_d M z k s → KPair_d M z' m t →
        Rd_entry_d (M := M) z z' p) := by
  let kp := ZF.modelsKP Z
  let I := kp_pair_l kp
  obtain ⟨S, hS⟩ := ZF.fseq_space_exists_l I Z hw Z₀
  obtain ⟨P, prod⟩ := ZF.exists_cartesianProduct Z I w S
  obtainₛ X, hX := ⟪z ∈ P | ∃ k s, k ∈ w ∧ fn0_sat_l(k, Z₀, s) ∧ kpair0_sat_l(z, k, s)⟫ using I
  have memX z : M.mem z X ↔ ∃ k s, M.mem k w ∧ Fn0_d (M := M) k Z₀ s ∧ KPair_d M z k s := by
    refine (hX z).trans ⟨fun h => h.2, fun ⟨k, s, hk, hs, kz⟩ => ?_⟩
    exact ⟨(prod z).mpr ⟨k, hk, s, (hS s).mpr ⟨k, hk, fn0_function_l kp hs⟩, kz⟩, k, s, hk, hs, kz⟩
  have pred_or_empty (k : M.Domain) (hk : M.mem k w) :
      (∀ a, ¬ M.mem a k) ∨ ∃ m, M.mem m w ∧ ∀ a, M.mem a k ↔ M.mem a m ∨ a = m := by
    obtainₛ W, hW := ⟪x ∈ w | (∀ a, ¬ a ∈ x) ∨
      ∃ m ∈ w, ∀ a, a ∈ x ↔ a ∈ m ∨ a = m⟫ using I
    have ind : M.IsInductive W := by
      refine ⟨?_, ?_⟩
      · obtain ⟨e0, he0, mem0⟩ := hw.1.1
        exact ⟨e0, he0, (hW e0).mpr ⟨mem0, Or.inl he0⟩⟩
      · intro x hx
        have hxw : M.mem x w := ((hW x).mp hx).1
        obtain ⟨y, hy, hyw⟩ := hw.1.2 x hxw
        refine ⟨y, ?_, (hW y).mpr ⟨hyw, Or.inr ⟨x, hxw, fun a => ?_⟩⟩⟩
        · exact hy
        · exact (hy a).trans (or_congr_right ⟨fun h => Z.1.eq_of_same_members _ _ h,
            fun h => h ▸ fun _ => Iff.rfl⟩)
    exact ((hW k).mp (hw.2 W ind k hk)).2
  obtainₛ (point) p, hp, lawp := ⟪z ∈ X ↦ z' ∈ X |
    ∃ k s, k ∈ w ∧ fn0_sat_l(k, Z₀, s) ∧ kpair0_sat_l(z, k, s) ∧
      (((∀ a, ¬ a ∈ k) ∧ z' = z) ∨
       (∃ m t, m ∈ w ∧ (∀ a, a ∈ k ↔ a ∈ m ∨ a = m) ∧
          fn0_sat_l(m, Z₀, t) ∧
          (∀ a ∈ m, ∀ y, rd_entry0_sat_l(a, y, t) ↔ rd_entry0_sat_l(a, y, s)) ∧
          kpair0_sat_l(z', m, t)))⟫ using I
  case value =>
    intro z hz
    obtain ⟨k, s, hk, hs, kz⟩ := (memX z).mp hz
    rcases pred_or_empty k hk with empty | ⟨m, hm, succ⟩
    · refine ⟨z, hz, ⟨k, s, hk, hs, kz, Or.inl ⟨empty, rfl⟩⟩, ?_⟩
      rintro z' ⟨k', s', hk', hs', kz', branch⟩
      obtain ⟨rfl, rfl⟩ := kpair_injective_l M kz' kz
      rcases branch with ⟨_, eq⟩ | ⟨m, _, _, succ, _, _, _⟩
      · exact eq.symm
      · exact False.elim (empty m ((succ m).mpr (Or.inr rfl)))
    · obtainₛ t, ht := ⟪q ∈ s | ∃ a y, a ∈ m ∧ y ∈ Z₀ ∧ kpair0_sat_l(q, a, y)⟫ using I
      have ft : Fn0_d (M := M) m Z₀ t := by
        refine ⟨?_, ?_, ?_⟩
        · intro q hq
          obtain ⟨_, a, y, ha, hy, kq⟩ := (ht q).mp hq
          exact ⟨a, ha, y, hy, kq⟩
        · intro a ha
          have hak : M.mem a k := (succ a).mpr (Or.inl ha)
          obtain ⟨y, hy, ⟨q, kq, qs⟩⟩ := hs.2.1 a hak
          exact ⟨y, hy, q, kq, (ht q).mpr ⟨qs, a, y, ha, hy, kq⟩⟩
        · intro a ha y hy y' hy' h1 h2
          have hak : M.mem a k := (succ a).mpr (Or.inl ha)
          obtain ⟨q1, k1, q1t⟩ := h1
          obtain ⟨q2, k2, q2t⟩ := h2
          exact hs.2.2 a hak y hy y' hy' ⟨q1, k1, ((ht q1).mp q1t).1⟩ ⟨q2, k2, ((ht q2).mp q2t).1⟩
      have agree : ∀ a, M.mem a m → ∀ y, Rd_entry_d (M := M) a y t ↔ Rd_entry_d (M := M) a y s := by
        intro a ha y
        constructor
        · rintro ⟨q, kq, qt⟩; exact ⟨q, kq, ((ht q).mp qt).1⟩
        · rintro ⟨q, kq, qs⟩
          have hy := (hs.bound_l ⟨q, kq, qs⟩).2
          exact ⟨q, kq, (ht q).mpr ⟨qs, a, y, ha, hy, kq⟩⟩
      obtain ⟨z', kz'⟩ := I.total m t
      have hz' : M.mem z' X := (memX z').mpr ⟨m, t, hm, ft, kz'⟩
      refine ⟨z', hz', ⟨k, s, hk, hs, kz, Or.inr ⟨m, t, hm, succ, ft, agree, kz'⟩⟩, ?_⟩
      rintro z'' ⟨k', s', hk', hs', kz'', branch⟩
      obtain ⟨rfl, rfl⟩ := kpair_injective_l M kz'' kz
      rcases branch with ⟨empty, _⟩ | ⟨m', t', hm', succ', ft', agree', kz'''⟩
      · exact False.elim (empty m ((succ m).mpr (Or.inr rfl)))
      · have eqm : m' = m := Classical.byContradiction fun ne => by
          have h1 : M.mem m' m :=
            ((succ m').mp ((succ' m').mpr (Or.inr rfl))).resolve_right ne
          have h2 : M.mem m m' :=
            ((succ' m).mp ((succ m).mpr (Or.inr rfl))).resolve_right (Ne.symm ne)
          obtainₛ Tr, hTr := ⟪x ∈ w | ∀ u ∈ x, ∀ v ∈ u, v ∈ x⟫ using I
          have indTr : M.IsInductive Tr := by
            refine ⟨?_, ?_⟩
            · obtain ⟨e0, he0, mem0⟩ := hw.1.1
              exact ⟨e0, he0, (hTr e0).mpr ⟨mem0, fun u hu => False.elim (he0 u hu)⟩⟩
            · intro x hx
              have ⟨hxw, hxt⟩ := (hTr x).mp hx
              obtain ⟨y, hy, hyw⟩ := hw.1.2 x hxw
              refine ⟨y, hy, (hTr y).mpr ⟨hyw, fun u hu v hv => (hy v).mpr (Or.inl ?_)⟩⟩
              rcases (hy u).mp hu with hux | heq
              · exact hxt u hux v hv
              · exact (Z.1.eq_of_same_members u x heq) ▸ hv
          have tm := ((hTr m).mp (hw.2 Tr indTr m hm)).2
          exact KP.mem_irrefl_d kp m (tm m' h1 m h2)
        subst m'
        have eqt : t' = t := by
          apply Z.1.eq_of_same_members
          intro q
          constructor
          · intro hq
            obtain ⟨a, ha, y, hy, kq⟩ := ft'.1 q hq
            obtain ⟨q', kq', q't⟩ := (agree a ha y).mpr ((agree' a ha y).mp ⟨q, kq, hq⟩)
            exact (I.unique kq kq') ▸ q't
          · intro hq
            obtain ⟨a, ha, y, hy, kq⟩ := ft.1 q hq
            obtain ⟨q', kq', q't'⟩ := (agree' a ha y).mpr ((agree a ha y).mp ⟨q, kq, hq⟩)
            exact (I.unique kq kq') ▸ q't'
        subst t'
        exact I.unique kz' kz'''
  refine ⟨S, X, p, hS, memX, fn0_of_function_l kp hp, ?_⟩
  intro k s m t z z' hk hm succ hs ft agree kz kz'
  have hz : M.mem z X := (memX z).mpr ⟨k, s, hk, hs, kz⟩
  exact (lawp z z').mpr ⟨hz, k, s, hk, hs, kz, Or.inr ⟨m, t, hm, succ, ft, agree, kz'⟩⟩

/-! ## 4. Closing `labels_exists_in_tower` via CSB + `gs_number_exists_l` -/

/-- In any ZF model `M` with `M.IsOmega w`, there exists a bijection
`Q : w ≃ w^{<ω}` satisfying `Labels (M := M) w Q`. -/
theorem labels_exists_of_isOmega (Z : M.Models ZF) {w : M.Domain}
    (hw : M.IsOmega w) :
    ∃ Q, Labels (M := M) w Q := by
  let kp := ZF.modelsKP Z
  let I := kp_pair_l kp
  obtain ⟨T, ht⟩ := ZF.fseq_space_exists_l I Z hw w
  obtain ⟨J, hJ⟩ := gs_number_exists_l I Z hw ht
  have le_Tw : M.CardinalLessOrEqual I T w := ⟨J, hJ.function⟩
  obtain ⟨e0, he0, mem0⟩ := hw.1.1
  obtain ⟨e1, he1, mem1⟩ := hw.1.2 e0 mem0
  have he1_eq (a : M.Domain) : M.mem a e1 ↔ a = e0 := by
    refine (he1 a).trans ⟨fun h => ?_, fun h => Or.inr (h ▸ fun _ => Iff.rfl)⟩
    rcases h with h | h
    · exact False.elim (he0 a h)
    · exact Z.1.eq_of_same_members _ _ h
  obtainₛ (point) ι, hι, lawι := ⟪n ∈ w ↦ s ∈ T |
    fn0_sat_l(e1, w, s) ∧ rd_entry0_sat_l(e0, n, s)⟫ using I
  case value =>
    intro n hn
    obtain ⟨q, kq⟩ := I.total e0 n
    obtain ⟨s, hs⟩ := KP.exists_singleton kp q
    have fs : Fn0_d (M := M) e1 w s := by
      refine ⟨?_, ?_, ?_⟩
      · intro r hr
        have eq := (hs r).mp hr; subst r
        exact ⟨e0, (he1_eq e0).mpr rfl, n, hn, kq⟩
      · intro a ha
        have eq := (he1_eq a).mp ha; subst a
        exact ⟨n, hn, q, kq, (hs q).mpr rfl⟩
      · intro a ha y hy y' hy' ⟨q1, k1, h1⟩ ⟨q2, k2, h2⟩
        have eq1 := (hs q1).mp h1; subst q1
        have eq2 := (hs q2).mp h2; subst q2
        exact (kpair_injective_l M k1 k2).2
    have hsT : M.mem s T := (ht s).mpr ⟨e1, mem1, fn0_function_l kp fs⟩
    refine ⟨s, hsT, ⟨fs, q, kq, (hs q).mpr rfl⟩, ?_⟩
    rintro s' ⟨fs', q', kq', q's'⟩
    have eqq : q' = q := I.unique kq' kq
    subst q'
    apply Z.1.eq_of_same_members
    intro r
    constructor
    · intro hr
      exact ((hs r).mp hr) ▸ q's'
    · intro hr
      obtain ⟨a, ha, y, hy, kr⟩ := fs'.1 r hr
      have eqa := (he1_eq a).mp ha; subst a
      have eqy : y = n :=
        fs'.2.2 e0 ((he1_eq e0).mpr rfl) y hy n hn ⟨r, kr, hr⟩ ⟨q, kq, q's'⟩
      subst y
      exact (hs r).mpr (I.unique kr kq)
  have inj_ι : M.IsSetInjectionFromTo I ι w T := by
    have fι := fn0_of_function_l kp hι
    refine ⟨hι, ?_⟩
    intro n1 n2 s h1 h2
    have hn1 := (fι.bound_l h1).1
    have hn2 := (fι.bound_l h2).1
    have e1h := ((lawι n1 s).mp h1).2.2
    have e2h := ((lawι n2 s).mp h2).2.2
    have fs := ((lawι n1 s).mp h1).2.1
    exact fs.2.2 e0 ((he1_eq e0).mpr rfl) n1 hn1 n2 hn2 e1h e2h
  have le_wT : M.CardinalLessOrEqual I w T := ⟨ι, inj_ι⟩
  obtain ⟨Q, bij⟩ := ZF.equinumerous_of_cardinalLessOrEqual Z I le_wT le_Tw
  have fq : Fn0_d (M := M) w T Q := fn0_of_function_l kp bij.1.1
  refine ⟨Q, ⟨T, fq⟩, ?_, ?_⟩
  · intro s
    constructor
    · rintro ⟨k, hk, fk⟩
      have hsT : M.mem s T := (ht s).mpr ⟨k, hk, fn0_function_l kp fk⟩
      obtain ⟨n, hn, ns⟩ := bij.2 s hsT
      exact ⟨n, hn, ns⟩
    · rintro ⟨n, _, ns⟩
      obtain ⟨k, hk, fk⟩ := (ht s).mp (fq.bound_l ns).2
      exact ⟨k, hk, fn0_of_function_l kp fk⟩
  · intro n m s ns ms
    exact bij.1.2 n m s ns ms

/-- `Labels (j w) Q` exists inside the raw tower quotient `N` since `N ⊨ ZFC`. -/
theorem labels_exists_in_tower (CM : M.Models ZFC)
    {w δ V P U : M.Domain} {J : M.Domain → Prop}
    (order : ∀ a b, Entry_d M a b U ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
    (g : Generic_d M P U P J)
    (hw : M.IsOmega w) (rank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) δ V)
    (carrier : Ct_carrier_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) w V P)
    (a : CountablePresentation CM order g) :
    ∃ Q, Labels (M := ft_structure_l (ZFC.models_zf_l CM) order g) (a.j w) Q := by
  let Z := ZFC.models_zf_l CM
  let ZN := ZFC.models_zf_l (ft_models_zfc_l CM hw rank (Ct_carrier_d.refines_l _ carrier) order g)
  have el : Elementary a.j := countable_elementary CM order g hw rank carrier a
  let ρ : Env M 1 := ⟨fun _ => w, fun _ => w⟩
  have hwN : (ft_structure_l Z order g).IsOmega (a.j w) :=
    (Formula.satisfies_isOmega_iff (image_env_l a.j ρ) .newest).mp
      ((el _ (by simp -implicitDefEqProofs) ρ).mp
        ((Formula.satisfies_isOmega_iff ρ .newest).mpr hw))
  exact labels_exists_of_isOmega ZN hwN

/-! ## 5. Conditional assembly of `Normalized` -/

theorem normalized_of_leveled_system (CM : M.Models ZFC)
    {w _δ _V P U R T : M.Domain} {J : M.Domain → Prop}
    (order : ∀ a b, Entry_d M a b U ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
    (g : Generic_d M P U P J)
    (a : CountablePresentation CM order g)
    (A : (extension_l M (ZFC.models_zf_l CM) P U P J).Domain)
    (X p : M.Domain)
    (Q : (ft_structure_l (ZFC.models_zf_l CM) order g).Domain)
    (S G : (extension_l M (ZFC.models_zf_l CM) P U P J).Domain)
    (fp : Fn0_d (M := M) X X p)
    (labels : Labels (M := ft_structure_l (ZFC.models_zf_l CM) order g) (a.j w) Q)
    (fg : Fn0_d (M := extension_l M (ZFC.models_zf_l CM) P U P J) (a.e.map w) S G)
    (good : ∀ n ν, Rd_entry_d n ν G →
      FilterZF.Maximal_d (a.e.map X) ν ∧ CompleteOn (a.e.map T) ν)
    (proj : ∀ x, (extension_l M (ZFC.models_zf_l CM) P U P J).mem x (a.i.map (a.j R)) →
      ∀ n m ν ρ, Rd_entry_d n ν G → Rd_entry_d m ρ G →
        Step (a.i.map Q) x n m → Projects ν ρ (a.e.map p))
    (test : ∀ x, (extension_l M (ZFC.models_zf_l CM) P U P J).mem x (a.i.map (a.j R)) →
      ((extension_l M (ZFC.models_zf_l CM) P U P J).mem x A ↔
        ¬ BadBranch (a.e.map w) (a.e.map X) (a.i.map Q) (a.e.map p) G x)) :
    Normalized CM order g a w R T A :=
  ⟨X, p, Q, S, G, fp, labels, fg, good, proj, test⟩

end UltimateL.Sealing.Measure
