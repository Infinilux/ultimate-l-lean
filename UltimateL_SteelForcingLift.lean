import UltimateL_SteelRQComplement

/-!
# Track 5 (Round 2): Alphabet-injection tree recoding and forcing-lift glue

This module builds on `UltimateL_SteelRQComplement.lean` to prove:
1. `exists_coord_inj`: lifts any internal injection `ι : α ↪ H` to the
   coordinatewise injection `e = id_w × ι : (w × α) ↪ (w × H)` preserving
   the first (`w`) coordinate.
2. `recode_tree_of_inj`: pushes any tree `T₀ ⊆ (w × α)^{<w}` forward along
   `e` to `T₁ ⊆ (w × H)^{<w}` and proves `Tree_d F₁ T₁` together with exact
   `Tp_projection_d` invariance for all reals (no standard-`ω` assumption).
3. `unify_ground_pair_exact`: unifies any two complementary trees `(T₀, T₁)`
   with `T₁` on ordinal alphabet `Λ` onto a single ordinal alphabet `H`,
   yielding `GroundPair Z w R A H Y F T₀' T₁'` literally.
4. `qComplements_of_empty_or_checked`: routes empty posets through
   `qComplements_empty_poset` and nonempty posets through `qComplements_iff`.

Zero `sorry`, zero new axioms.
-/

namespace UltimateL.Sealing.Measure

open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing

universe u
variable {M : Structure.{u}}

/-! ## 1. Coordinatewise injection `id_w × ι : (w × α) ↪ (w × H)` -/

/-- Exact specification of a coordinatewise injection `e = id_w × ι` from
`Q = w × α` to `Y = w × H`. -/
structure CoordInj (Z : M.Models ZF)
    (w α H Q Y ι e : M.Domain) : Prop where
  inj : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) e Q Y
  graph : ∀ p q, M.PairMember (kp_pair_l (ZF.modelsKP Z)) p q e ↔
    M.mem p Q ∧ M.mem q Y ∧
      ∃ a b c,
        (kp_pair_l (ZF.modelsKP Z)).Codes p a b ∧
        (kp_pair_l (ZF.modelsKP Z)).Codes q a c ∧
        M.PairMember (kp_pair_l (ZF.modelsKP Z)) b c ι

/-- Lift an internal injection `ι : α ↪ H` to `e = id_w × ι : (w × α) ↪ (w × H)`. -/
theorem exists_coord_inj
    (Z : M.Models ZF) {w α H Q Y ι : M.Domain}
    (pair₀ : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) Q w α)
    (pair₁ : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) Y w H)
    (hι : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) ι α H) :
    ∃ e, CoordInj Z w α H Q Y ι e := by
  let I := kp_pair_l (ZF.modelsKP Z)
  obtainₛ (point) id_w, hid, hid_gr := ⟪a ∈ w ↦ b ∈ w | a = b⟫ using I
  let env : Env M 2 := ⟨Fin.cases id_w <| Fin.cases ι Fin.elim0, fun _ => w⟩
  have sat := Definitional.Project.Formula.denote_cartesianProductValue_iff I env
  obtainₛ (point) e, ef, gr := ⟪p ∈ Q ↦ q ∈ Y | sat(p, q)⟫ using I
  case value =>
    intro p hp
    obtain ⟨a, ha, b, hb, hbp⟩ := (pair₀ p).mp hp
    obtain ⟨c, hc, hbc⟩ := hι.1.2.2 b hb
    obtain ⟨q, hq⟩ := I.total a c
    have hqY : M.mem q Y := (pair₁ q).mpr ⟨a, ha, c, hc, hq⟩
    have haa : M.PairMember I a a id_w := (hid_gr a a).mpr ⟨ha, rfl⟩
    refine ⟨q, hqY, ⟨a, b, a, c, hbp, haa, hbc, hq⟩, fun q' hq' => ?_⟩
    obtain ⟨a', b', a'', c', hbp', haa', hbc', hq'⟩ := hq'
    obtain ⟨rfl, rfl⟩ := I.injective hbp hbp'
    obtain rfl := hid.1.2 a a a'' haa haa'
    obtain rfl := hι.1.1.2 b c c' hbc hbc'
    exact I.unique hq hq'
  have graph : ∀ p q, M.PairMember I p q e ↔
      M.mem p Q ∧ M.mem q Y ∧
        ∃ a b c, I.Codes p a b ∧ I.Codes q a c ∧ M.PairMember I b c ι := by
    intro p q
    refine (gr p q).trans ?_
    constructor
    · rintro ⟨hp, a, b, a', c, hbp, haa', hbc, hq⟩
      obtain ⟨ha, rfl⟩ := (hid_gr a a').mp haa'
      have hb : M.mem b α := by
        obtain ⟨a₀, _, b₀, hb₀, hbp₀⟩ := (pair₀ p).mp hp
        obtain ⟨_, rfl⟩ := I.injective hbp hbp₀
        exact hb₀
      have hc : M.mem c H := hι.1.output_mem_of_pairMember hbc
      have hqY : M.mem q Y := (pair₁ q).mpr ⟨a, ha, c, hc, hq⟩
      exact ⟨hp, hqY, a, b, c, hbp, hq, hbc⟩
    · rintro ⟨hp, _, a, b, c, hbp, hq, hbc⟩
      have ha : M.mem a w := by
        obtain ⟨a₀, ha₀, _, _, hbp₀⟩ := (pair₀ p).mp hp
        obtain ⟨rfl, _⟩ := I.injective hbp hbp₀
        exact ha₀
      exact ⟨hp, a, b, a, c, hbp, (hid_gr a a).mpr ⟨ha, rfl⟩, hbc, hq⟩
  have inj_e : M.IsSetInjectionFromTo I e Q Y := by
    refine ⟨ef, fun p₁ p₂ q hp₁ hp₂ => ?_⟩
    obtain ⟨_, _, a₁, b₁, c₁, h1p, h1q, h1ι⟩ := (graph p₁ q).mp hp₁
    obtain ⟨_, _, a₂, b₂, c₂, h2p, h2q, h2ι⟩ := (graph p₂ q).mp hp₂
    obtain ⟨rfl, rfl⟩ := I.injective h1q h2q
    obtain rfl := hι.2 b₁ b₂ c₁ h1ι h2ι
    exact I.unique h1p h2p
  exact ⟨e, ⟨inj_e, graph⟩⟩

/-! ## 2. Tree recoding along `CoordInj` with exact projection invariance -/

/-- Push a tree `T₀ ⊆ F₀` along a coordinatewise injection `e = id_w × ι`
into `T₁ ⊆ F₁`, preserving `Tree_d` and exact left projections `Tp_projection_d`. -/
theorem recode_tree_of_inj
    (Z : M.Models ZF) {w α H Q Y F₀ F₁ ι e T₀ : M.Domain}
    (hw : M.IsOmega w)
    (he : CoordInj Z w α H Q Y ι e)
    (space₀ : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) w Q F₀)
    (space₁ : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) w Y F₁)
    (tree₀ : Tree_d F₀ T₀) :
    let I := kp_pair_l (ZF.modelsKP Z)
    ∃ T₁, Tree_d F₁ T₁ ∧
      (∀ s, M.mem s T₁ ↔ M.mem s F₁ ∧ ∃ t, M.mem t T₀ ∧ Fseq_recode_d I e t s) ∧
      ∀ x, Tp_projection_d I w w Y F₁ T₁ x ↔ Tp_projection_d I w w Q F₀ T₀ x := by
  let I := kp_pair_l (ZF.modelsKP Z)
  let kp := ZF.modelsKP Z
  have ow := hw.isOrdinal kp
  obtainₛ T₁, hT₁ := ⟪s ∈ F₁ | ∃ t ∈ T₀, Fseq_recode_d(e, t, s)⟫ using I
  have tree₁ : Tree_d F₁ T₁ := by
    refine ⟨fun s hs => ((hT₁ s).mp hs).1, fun s hs r hr rs => ?_⟩
    obtain ⟨_, t, htT, hts⟩ := (hT₁ s).mp hs
    obtain ⟨n, _, tf⟩ := (space₀ t).mp (tree₀.1 t htT)
    obtain ⟨m, hm, rf⟩ := (space₁ r).mp hr
    have sf : M.IsSetFunctionFromTo I s n Y := hts.function_l I Z he.inj.1 tf
    have cut := (ds_restrict_iff_l I rf sf.1).mpr rs
    have mn : M.MemberSubset m n := fun i im => by
      obtain ⟨p, _, ip⟩ := rf.2.2 i im
      exact sf.input_mem_of_pairMember ((cut.2 i p).mp ip).2
    obtainₛ t', ht' := ⟪t ↾ m⟫ using I
    have t'f : M.IsSetFunctionFromTo I t' m Q := ht'.isSetFunctionFromTo tf mn
    have t't : M.MemberSubset t' t := (ds_restrict_iff_l I t'f tf.1).mp ht'
    have t'F : M.mem t' F₀ := (space₀ t').mpr ⟨m, hm, t'f⟩
    have t'T : M.mem t' T₀ := tree₀.2 t htT t' t'F t't
    have rec' : Fseq_recode_d I e t' r := by
      refine ⟨rf.1.1, fun i y => ⟨fun iy => ?_, fun ⟨p, ip, py⟩ => ?_⟩⟩
      · have im : M.mem i m := rf.input_mem_of_pairMember iy
        have is_ : M.PairMember I i y s := ((cut.2 i y).mp iy).2
        obtain ⟨p, ip, py⟩ := (hts.2 i y).mp is_
        exact ⟨p, (ht'.2 i p).mpr ⟨im, ip⟩, py⟩
      · obtain ⟨im, ip⟩ := (ht'.2 i p).mp ip
        have is_ : M.PairMember I i y s := (hts.2 i y).mpr ⟨p, ip, py⟩
        exact (cut.2 i y).mpr ⟨im, is_⟩
    exact (hT₁ r).mpr ⟨hr, t', t'T, rec'⟩
  -- Left-projection preservation along `e = id_w × ι`.
  have proj_push {q q' x : M.Domain}
      (qf : M.IsSetFunctionFromTo I q w Q)
      (rec : Fseq_recode_d I e q q')
      (px : M.IsLeftFunctionProjection I x q w w) :
      M.IsLeftFunctionProjection I x q' w w := by
    refine ⟨px.1, fun i a => (px.2 i a).trans ⟨?_, ?_⟩⟩
    · rintro ⟨p, b, ip, hbp⟩
      have hpQ := qf.output_mem_of_pairMember ip
      obtain ⟨p', _, hpp'⟩ := he.inj.1.2.2 p hpQ
      obtain ⟨_, _, a', b', c, hap, hap', _⟩ := (he.graph p p').mp hpp'
      obtain ⟨rfl, rfl⟩ := I.injective hap hbp
      exact ⟨p', c, (rec.2 i p').mpr ⟨p, ip, hpp'⟩, hap'⟩
    · rintro ⟨p', c, ip', hcp'⟩
      obtain ⟨p, ip, hpp'⟩ := (rec.2 i p').mp ip'
      obtain ⟨_, _, a', b, c', hap, hap', _⟩ := (he.graph p p').mp hpp'
      obtain ⟨rfl, rfl⟩ := I.injective hap' hcp'
      exact ⟨p, b, ip, hap⟩
  have proj_pull {q q' x : M.Domain}
      (qf : M.IsSetFunctionFromTo I q w Q)
      (rec : Fseq_recode_d I e q q')
      (px' : M.IsLeftFunctionProjection I x q' w w) :
      M.IsLeftFunctionProjection I x q w w := by
    refine ⟨px'.1, fun i a => (px'.2 i a).trans ⟨?_, ?_⟩⟩
    · rintro ⟨p', c, ip', hcp'⟩
      obtain ⟨p, ip, hpp'⟩ := (rec.2 i p').mp ip'
      obtain ⟨_, _, a', b, c', hap, hap', _⟩ := (he.graph p p').mp hpp'
      obtain ⟨rfl, rfl⟩ := I.injective hap' hcp'
      exact ⟨p, b, ip, hap⟩
    · rintro ⟨p, b, ip, hbp⟩
      have hpQ : M.mem p Q := qf.output_mem_of_pairMember ip
      obtain ⟨p', _, hpp'⟩ := he.inj.1.2.2 p hpQ
      obtain ⟨_, _, a', b', c, hap, hap', _⟩ := (he.graph p p').mp hpp'
      obtain ⟨rfl, rfl⟩ := I.injective hap hbp
      exact ⟨p', c, (rec.2 i p').mpr ⟨p, ip, hpp'⟩, hap'⟩
  refine ⟨T₁, tree₁, hT₁, fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨q', q'f, br', px'⟩
    have in_range : ∀ i, M.mem i w → ∀ p', M.PairMember I i p' q' →
        ∃ p, M.mem p Q ∧ M.PairMember I p p' e := by
      intro i hi p' ip'
      obtain ⟨n, suc, nw⟩ := hw.1.2 i hi
      obtain ⟨r, hrT, cut⟩ := (tree_branch_l I Z hw space₁ q'f).mp br' n nw
      obtain ⟨_, t, htT, htr⟩ := (hT₁ r).mp hrT
      obtain ⟨_, _, tf⟩ := (space₀ t).mp (tree₀.1 t htT)
      have ir : M.PairMember I i p' r := (cut.2 i p').mpr ⟨suc.predecessor_mem, ip'⟩
      obtain ⟨p, ip, hpp'⟩ := (htr.2 i p').mp ir
      exact ⟨p, tf.output_mem_of_pairMember ip, hpp'⟩
    obtainₛ (point) q, qf, qgr := ⟪i ∈ w ↦ p ∈ Q |
      ∃ p', Formula.satisfies_orderedPairMem_iff(i, p', q') ∧
        Formula.satisfies_orderedPairMem_iff(p, p', e)⟫ using I
    case value =>
      intro i hi
      obtain ⟨p', _, ip'⟩ := q'f.2.2 i hi
      obtain ⟨p, hpQ, hpp'⟩ := in_range i hi p' ip'
      refine ⟨p, hpQ, ⟨p', ip', hpp'⟩, fun p₂ hp₂ => ?_⟩
      obtain ⟨p₂', ip₂', hpp₂'⟩ := hp₂
      have ep := q'f.1.2 i p₂' p' ip₂' ip'
      subst p₂'
      exact (he.inj.2 p₂ p p' hpp₂' hpp').symm
    have hrec : Fseq_recode_d I e q q' := by
      refine ⟨q'f.1.1, fun i p' => ⟨fun ip' => ?_, fun ⟨p, ip, hpp'⟩ => ?_⟩⟩
      · have hi := q'f.input_mem_of_pairMember ip'
        obtain ⟨p, hpQ, hpp'⟩ := in_range i hi p' ip'
        exact ⟨p, (qgr i p).mpr ⟨hi, p', ip', hpp'⟩, hpp'⟩
      · obtain ⟨_, p₂', ip₂', hpp₂'⟩ := (qgr i p).mp ip
        have ep := he.inj.1.1.2 p p₂' p' hpp₂' hpp'
        subst p₂'
        exact ip₂'
    have br : Branch_d F₀ T₀ q := by
      apply (tree_branch_l I Z hw space₀ qf).mpr
      intro n hn
      obtain ⟨r, hrT, cut⟩ := (tree_branch_l I Z hw space₁ q'f).mp br' n hn
      obtain ⟨_, t, htT, htr⟩ := (hT₁ r).mp hrT
      obtain ⟨m, _, tf⟩ := (space₀ t).mp (tree₀.1 t htT)
      have rf := htr.function_l I Z he.inj.1 tf
      have eq_mn : m = n :=
        rf.2.1.eq Z.1 (cut.isSetFunctionFromTo q'f (ow.transitive.memberSubset hn)).2.1
      subst m
      refine ⟨t, htT, (ds_restrict_iff_l I tf qf.1).mpr ?_⟩
      intro z hz
      obtain ⟨i, p, hc⟩ := tf.1.1 z hz
      have ip : M.PairMember I i p t := ⟨z, hc, hz⟩
      have hi : M.mem i n := tf.input_mem_of_pairMember ip
      obtain ⟨p', _, hpp'⟩ := he.inj.1.2.2 p (tf.output_mem_of_pairMember ip)
      have ir : M.PairMember I i p' r := (htr.2 i p').mpr ⟨p, ip, hpp'⟩
      have iq' : M.PairMember I i p' q' := ((cut.2 i p').mp ir).2
      have iq : M.PairMember I i p q :=
        (qgr i p).mpr ⟨ow.transitive n hn i hi, p', iq', hpp'⟩
      obtain ⟨z', hc', hz'⟩ := iq
      exact I.unique hc' hc ▸ hz'
    exact ⟨q, qf, br, proj_pull qf hrec px'⟩
  · rintro ⟨q, qf, br, px⟩
    obtain ⟨q', q'f, hrec⟩ := ZF.fseq_compose_l I Z he.inj.1 qf
    have br' : Branch_d F₁ T₁ q' := by
      apply (tree_branch_l I Z hw space₁ q'f).mpr
      intro n hn
      obtain ⟨t, htT, cut⟩ := (tree_branch_l I Z hw space₀ qf).mp br n hn
      obtain ⟨m, _, tf⟩ := (space₀ t).mp (tree₀.1 t htT)
      have eq_mn : m = n :=
        tf.2.1.eq Z.1 (cut.isSetFunctionFromTo qf (ow.transitive.memberSubset hn)).2.1
      subst m
      obtain ⟨r, rf, htr⟩ := ZF.fseq_compose_l I Z he.inj.1 tf
      have hrF : M.mem r F₁ := (space₁ r).mpr ⟨n, hn, rf⟩
      have hrT : M.mem r T₁ := (hT₁ r).mpr ⟨hrF, t, htT, htr⟩
      have cut' : M.IsRestrictionOf I r q' n := by
        refine (ds_restrict_iff_l I rf q'f.1).mpr fun z hz => ?_
        obtain ⟨i, p', hc⟩ := rf.1.1 z hz
        obtain ⟨p, ip, hpp'⟩ := (htr.2 i p').mp ⟨z, hc, hz⟩
        have iq : M.PairMember I i p q := ((cut.2 i p).mp ip).2
        obtain ⟨z', hc', hz'⟩ := (hrec.2 i p').mpr ⟨p, iq, hpp'⟩
        exact I.unique hc' hc ▸ hz'
      exact ⟨r, hrT, cut'⟩
    exact ⟨q', q'f, br', proj_push qf hrec px⟩

/-! ## 3. Exact `GroundPair` unification onto a single ordinal alphabet -/

/-- Unify two complementary ground trees `(T₀, T₁)` (with `T₁` on ordinal
alphabet `Λ`) onto a single ordinal alphabet `H` so that
`GroundPair Z w R A H Y F T₀' T₁'` holds literally. -/
theorem unify_ground_pair_exact
    (CM : M.Models ZFC)
    {w R A P Λ Q_tree Y_tree T₀ H_tree R₀ T₁ : M.Domain}
    (real : Baire_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) w R)
    (oΛ : M.IsOrdinal Λ)
    (pair₀ : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) Q_tree w P)
    (pair₁ : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) H_tree w Λ)
    (space₀ : Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) w Q_tree Y_tree)
    (space₁ : Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) w H_tree R₀)
    (tree₀ : Tree_d Y_tree T₀)
    (tree₁ : Tree_d R₀ T₁)
    (proj₀ : ∀ x, Fn0_d w w x →
      (Tp_projection_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) w w Q_tree Y_tree T₀ x ↔
        M.mem x A))
    (proj₁ : ∀ x, Fn0_d w w x →
      (Tp_projection_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) w w H_tree R₀ T₁ x ↔
        ¬ M.mem x A)) :
    let Z := ZFC.models_zf_l CM
    let I := kp_pair_l (ZF.modelsKP Z)
    ∃ (H Y F ι₀ ι₁ e₀ e₁ T₀' T₁' : M.Domain),
      M.IsOrdinal H ∧
      M.IsCartesianProduct I Y w H ∧
      Fseq_space_d I w Y F ∧
      M.IsSetInjectionFromTo I ι₀ P H ∧
      M.IsSetInjectionFromTo I ι₁ Λ H ∧
      CoordInj Z w P H Q_tree Y ι₀ e₀ ∧
      CoordInj Z w Λ H H_tree Y ι₁ e₁ ∧
      (∀ s, M.mem s T₀' ↔ M.mem s F ∧ ∃ t, M.mem t T₀ ∧ Fseq_recode_d I e₀ t s) ∧
      (∀ s, M.mem s T₁' ↔ M.mem s F ∧ ∃ t, M.mem t T₁ ∧ Fseq_recode_d I e₁ t s) ∧
      GroundPair Z w R A H Y F T₀' T₁' := by
  let Z := ZFC.models_zf_l CM
  obtain ⟨H, Y, F, ι₀, ι₁, oH, pair, space, hι₀, hι₁⟩ :=
    exists_common_ordinal_alphabet (M := M) CM real.1 oΛ
  obtain ⟨e₀, he₀⟩ := exists_coord_inj Z pair₀ pair hι₀
  obtain ⟨e₁, he₁⟩ := exists_coord_inj Z pair₁ pair hι₁
  obtain ⟨T₀', tree₀', nodes₀', p₀'⟩ :=
    recode_tree_of_inj Z real.1 he₀ space₀ space tree₀
  obtain ⟨T₁', tree₁', nodes₁', p₁'⟩ :=
    recode_tree_of_inj Z real.1 he₁ space₁ space tree₁
  have gp : GroundPair Z w R A H Y F T₀' T₁' :=
    ⟨real, pair, space, tree₀', tree₁', fun x fx =>
      ⟨(p₀' x).trans (proj₀ x fx), (p₁' x).trans (proj₁ x fx)⟩⟩
  exact ⟨H, Y, F, ι₀, ι₁, e₀, e₁, T₀', T₁', oH, pair, space, hι₀, hι₁, he₀, he₁,
    nodes₀', nodes₁', gp⟩

/-! ## 4. Uniform `QComplements` wrapper (empty & nonempty posets) -/

/-- Discharges `QComplements` either vacuously when `B` is empty (via
`qComplements_empty_poset`) or from `ForcesChecked B U complement_m` when
`B` is nonempty (via `qComplements_iff`). -/
theorem qComplements_of_empty_or_checked
    {B U w Y F T₀' T₁' : M.Domain}
    (nonempty_case : (∃ b, M.mem b B) →
      ForcesChecked B U complement_m (fun i => [w, Y, F, T₀', T₁'].get i)) :
    QComplements (M := M) B U w Y F T₀' T₁' := by
  by_cases hne : ∃ b, M.mem b B
  · exact (qComplements_iff (M := M) B U w Y F T₀' T₁').mpr (nonempty_case hne)
  · exact qComplements_empty_poset (M := M) hne

end UltimateL.Sealing.Measure
