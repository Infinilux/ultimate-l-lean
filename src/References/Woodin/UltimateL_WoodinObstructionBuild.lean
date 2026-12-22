import UltimateL_WoodinDescentHelpers
import UltimateL_WoodinDescentEndToEnd

/-!
# Structural reductions around `Obstruction`, `Gap`, and `uniform_rank_definedOn`

Connects `Gap`, `no_codedWitness_of_gap`, `uniform_rank_definedOn`,
`¬ Obstruction`, `WoodinPointwise`, and Corollaries 3.8 & 3.9.
Introduces the minimal gap-scoped descent condition `CodedDescentAtGap`
and proves it is *equivalent* to `¬ Obstruction` (and hence to
`WoodinPointwise`), while strictly implied by `CodedDescent`.

No external well-foundedness or standard-`ω` assumption is used.
-/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing LargeCardinal Internal

/-- Gap-scoped version of `CodedDescent`: a `CodedWitness` is only required
for an actual non-captured real `x` in the reflected cut (with `TopGamma`
witness `g` and `¬ ODCapture`). -/
def CodedDescentAtGap : Prop :=
  ∀ (V : Structure.{0}) (C : V.Models ZFC),
    (∃ f : Nat → V.Domain, Function.Surjective f) → Ultimate (ZFC.models_zf_l C) →
    ∀ w R A S, Baire_d (pairs C) w R → V.MemberSubset A R →
      UniversalBaire (M := V) w R A → ∀ t : Seed (M := V) A R S,
      let H := ZFC.models_zf_l (relativeHOD_zfc (ZFC.models_zf_l C) t.transitive)
      ∀ d : RankCut H, ∀ k : (d.model H).Models ZFC, Ultimate (ZFC.models_zf_l k) →
        ∀ v r g, Baire_d (pairs k) v r → TopGamma (M := d.model H) v r g →
          ∀ x, (d.model H).mem x r → ¬ L_d (M := d.model H) x →
            V.mem x.val.val.val R →
            Od_d (M := relativeModel (ZFC.models_zf_l C) S) x.val.val →
            ¬ ODCapture (ZFC.models_zf_l k) r g x →
            CodedWitness H d (ZFC.models_zf_l k) v r x

/-- `CodedDescent` immediately implies the weaker `CodedDescentAtGap`. -/
theorem codedDescentAtGap_of_codedDescent (descent : CodedDescent) :
    CodedDescentAtGap := by
  intro V C cnt u w R A S hr sub ub t _ d k uk v r _ real _ x hx nonL out od _
  exact descent V C cnt u w R A S hr sub ub t d k uk v r real x hx nonL out od

/-- `CodedDescentAtGap` rules out any `Obstruction`. -/
theorem not_obstruction_of_codedDescentAtGap (h : CodedDescentAtGap) :
    ¬ Obstruction := by
  rintro ⟨V, C, cnt, u, w, R, A, S, hr, sub, ub, t, d, k, uk, gap⟩
  obtain ⟨v, r, g, real, good, x, hx, out, od, no⟩ := gap
  have nonL : ¬ L_d (M := d.model _) x := by
    intro con
    exact no ((capture_iff_od _ real hx).mp (capture_constructible _ good con))
  have cw := h V C cnt u w R A S hr sub ub t d k uk v r g real good x hx nonL out od no
  exact no (cw.odCapture _ _ _ real good hx)

/-- `¬ Obstruction` vacuously implies `CodedDescentAtGap`. -/
theorem codedDescentAtGap_of_not_obstruction (noObs : ¬ Obstruction) :
    CodedDescentAtGap := by
  intro V C cnt u w R A S hr sub ub t _ d k uk v r g real good x hx _ out od no
  exact (noObs ⟨V, C, cnt, u, w, R, A, S, hr, sub, ub, t, d, k, uk,
    v, r, g, real, good, x, hx, out, od, no⟩).elim

/-- Exact equivalence between `CodedDescentAtGap` and `¬ Obstruction`. -/
theorem codedDescentAtGap_iff_not_obstruction :
    CodedDescentAtGap ↔ ¬ Obstruction :=
  ⟨not_obstruction_of_codedDescentAtGap, codedDescentAtGap_of_not_obstruction⟩

/-- Exact equivalence between `CodedDescentAtGap` and `WoodinPointwise`. -/
theorem woodinPointwise_iff_codedDescentAtGap :
    WoodinPointwise ↔ CodedDescentAtGap :=
  woodin_iff_no_obstruction.trans codedDescentAtGap_iff_not_obstruction.symm

/-- `Derives ultimateZFC pointwiseSentence` from `CodedDescentAtGap`. -/
theorem pointwise_of_codedDescentAtGap (h : CodedDescentAtGap) :
    Derives ultimateZFC pointwiseSentence :=
  pointwise_iff_derives.mp (woodinPointwise_iff_codedDescentAtGap.mpr h)

/-- Refined `Gap` bundling the non-constructibility, absence of any
`CodedWitness`, and a uniform reflecting rank with `DefinedOn` inside the
relative model `L = relativeModel (ZFC.models_zf_l C) S` for any chosen
container `RL` of `x.val.val`. -/
def UniformGap {V : Structure.{0}} (C : V.Models ZFC)
    {R A S : V.Domain} (t : Seed (M := V) A R S)
    (d : RankCut (ZFC.models_zf_l (relativeHOD_zfc (ZFC.models_zf_l C) t.transitive)))
    (k : (d.model (ZFC.models_zf_l (relativeHOD_zfc (ZFC.models_zf_l C) t.transitive))).Models ZFC) :
    Prop :=
  let Z := ZFC.models_zf_l C
  let L := relativeModel Z S
  let ZL := la_model_zf_l S Z t.transitive
  let IL := kp_pair_l (ZF.modelsKP ZL)
  let H := ZFC.models_zf_l (relativeHOD_zfc Z t.transitive)
  let K := d.model H
  ∃ v r g, Baire_d (pairs k) v r ∧ TopGamma (M := K) v r g ∧
    ∃ x, K.mem x r ∧ ¬ L_d (M := K) x ∧
      V.mem x.val.val.val R ∧ Od_d (M := L) x.val.val ∧
      ¬ ODCapture (ZFC.models_zf_l k) r g x ∧
      ¬ CodedWitness H d (ZFC.models_zf_l k) v r x ∧
      ∀ RL : L.Domain, L.mem x.val.val RL →
        ∃ α X, V_d IL α X ∧ L.IsLimitOrdinal α ∧ L.mem RL X ∧
          Lr_reflect_d decode X ∧
          ∃ q, L.mem q α ∧ Od_eval_d IL q x.val.val ∧ DefinedOn (M := L) X x.val.val

/-- Every `Gap` upgrades to a `UniformGap` using `uniform_rank_definedOn` in
`relativeModel (ZFC.models_zf_l C) S` and `CodedWitness.odCapture`. -/
theorem uniformGap_of_gap {V : Structure.{0}} (C : V.Models ZFC)
    {R A S : V.Domain} (t : Seed (M := V) A R S)
    (d : RankCut (ZFC.models_zf_l (relativeHOD_zfc (ZFC.models_zf_l C) t.transitive)))
    (k : (d.model (ZFC.models_zf_l (relativeHOD_zfc (ZFC.models_zf_l C) t.transitive))).Models ZFC)
    (gap : Gap C t d k) :
    UniformGap C t d k := by
  let Z := ZFC.models_zf_l C
  let L := relativeModel Z S
  let ZL := la_model_zf_l S Z t.transitive
  obtain ⟨v, r, g, real, good, x, hx, out, od, no⟩ := gap
  have nonL : ¬ L_d (M := d.model _) x := by
    intro con
    exact no ((capture_iff_od _ real hx).mp (capture_constructible _ good con))
  have noCW : ¬ CodedWitness _ d (ZFC.models_zf_l k) v r x := by
    intro cw
    exact no (cw.odCapture _ _ _ real good hx)
  refine ⟨v, r, g, real, good, x, hx, nonL, out, od, no, noCW, ?_⟩
  intro RL hxRL
  obtain ⟨α, X, hV, hlim, hmem, href, hiff⟩ := uniform_rank_definedOn ZL RL
  exact ⟨α, X, hV, hlim, hmem, href, (hiff x.val.val hxRL).mp od⟩

/-- Forget the extra uniform-rank and non-constructibility data of a `UniformGap`. -/
theorem gap_of_uniformGap {V : Structure.{0}} (C : V.Models ZFC)
    {R A S : V.Domain} (t : Seed (M := V) A R S)
    (d : RankCut (ZFC.models_zf_l (relativeHOD_zfc (ZFC.models_zf_l C) t.transitive)))
    (k : (d.model (ZFC.models_zf_l (relativeHOD_zfc (ZFC.models_zf_l C) t.transitive))).Models ZFC)
    (ug : UniformGap C t d k) :
    Gap C t d k := by
  obtain ⟨v, r, g, real, good, x, hx, _, out, od, no, _, _⟩ := ug
  exact ⟨v, r, g, real, good, x, hx, out, od, no⟩

/-- Refined `Obstruction` whose witness is a `UniformGap`. -/
def UniformObstruction : Prop :=
  ∃ (M : Structure.{0}) (c : M.Models ZFC),
    (∃ f : Nat → M.Domain, Function.Surjective f) ∧ Ultimate (ZFC.models_zf_l c) ∧
    ∃ w R A S, Baire_d (pairs c) w R ∧ M.MemberSubset A R ∧
      UniversalBaire (M := M) w R A ∧ ∃ t : Seed (M := M) A R S,
        let H := ZFC.models_zf_l (relativeHOD_zfc (ZFC.models_zf_l c) t.transitive)
        ∃ e : RankCut H, ∃ k : (e.model H).Models ZFC,
          Ultimate (ZFC.models_zf_l k) ∧ UniformGap c t e k

/-- `Obstruction` and `UniformObstruction` are equivalent. -/
theorem obstruction_iff_uniformObstruction :
    Obstruction ↔ UniformObstruction := by
  constructor
  · rintro ⟨M, c, cnt, u, w, R, A, S, hr, sub, ub, t, e, k, uk, gap⟩
    exact ⟨M, c, cnt, u, w, R, A, S, hr, sub, ub, t, e, k, uk,
      uniformGap_of_gap c t e k gap⟩
  · rintro ⟨M, c, cnt, u, w, R, A, S, hr, sub, ub, t, e, k, uk, ug⟩
    exact ⟨M, c, cnt, u, w, R, A, S, hr, sub, ub, t, e, k, uk,
      gap_of_uniformGap c t e k ug⟩

/-- `WoodinPointwise` is equivalent to the absence of any `UniformObstruction`. -/
theorem woodin_iff_no_uniformObstruction :
    WoodinPointwise ↔ ¬ UniformObstruction :=
  woodin_iff_no_obstruction.trans (not_congr obstruction_iff_uniformObstruction)

/-- Corollary 3.8 from `TraceTests` and `¬ UniformObstruction`. -/
theorem cor38_of_no_uniformObstruction (tests : TraceTests.{0})
    (noObs : ¬ UniformObstruction) :
    Derives ultimateZFC (negative supercompactSentence) :=
  cor38_of_pointwise tests.inputs (woodin_iff_no_uniformObstruction.mpr noObs)

/-- Corollary 3.9 from `TraceTests`, `¬ UniformObstruction`, and consistency
of `conjectureTheory`. -/
theorem cor39_of_no_uniformObstruction (tests : TraceTests.{0})
    (noObs : ¬ UniformObstruction) (con : Consistent conjectureTheory) :
    ¬ ∃ χ : UnarySchema 1, ProvesCandidate conjectureTheory χ :=
  cor39_of_pointwise tests.inputs (woodin_iff_no_uniformObstruction.mpr noObs) con

/-- Corollary 3.8 from `TraceTests` and `CodedDescentAtGap`. -/
theorem cor38_of_codedDescentAtGap (tests : TraceTests.{0})
    (h : CodedDescentAtGap) :
    Derives ultimateZFC (negative supercompactSentence) :=
  cor38_of_pointwise tests.inputs (woodinPointwise_iff_codedDescentAtGap.mpr h)

/-- Corollary 3.9 from `TraceTests`, `CodedDescentAtGap`, and consistency
of `conjectureTheory`. -/
theorem cor39_of_codedDescentAtGap (tests : TraceTests.{0})
    (h : CodedDescentAtGap) (con : Consistent conjectureTheory) :
    ¬ ∃ χ : UnarySchema 1, ProvesCandidate conjectureTheory χ :=
  cor39_of_pointwise tests.inputs (woodinPointwise_iff_codedDescentAtGap.mpr h) con

/-- Every `Obstruction` directly yields a `no_codedWitness_of_gap` counterexample. -/
theorem exists_no_codedWitness_of_obstruction (obs : Obstruction) :
    ∃ (M : Structure.{0}) (c : M.Models ZFC),
      (∃ f : Nat → M.Domain, Function.Surjective f) ∧ Ultimate (ZFC.models_zf_l c) ∧
      ∃ w R A S, Baire_d (pairs c) w R ∧ M.MemberSubset A R ∧
        UniversalBaire (M := M) w R A ∧ ∃ t : Seed (M := M) A R S,
          let H := ZFC.models_zf_l (relativeHOD_zfc (ZFC.models_zf_l c) t.transitive)
          ∃ e : RankCut H, ∃ k : (e.model H).Models ZFC,
            Ultimate (ZFC.models_zf_l k) ∧
            ∃ v r x,
              Baire_d (pairs k) v r ∧
              (e.model H).mem x r ∧
              ¬ L_d (M := e.model H) x ∧
              M.mem x.val.val.val R ∧
              Od_d (M := relativeModel (ZFC.models_zf_l c) S) x.val.val ∧
              ¬ CodedWitness H e (ZFC.models_zf_l k) v r x := by
  obtain ⟨M, c, cnt, u, w, R, A, S, hr, sub, ub, t, e, k, uk, gap⟩ := obs
  exact ⟨M, c, cnt, u, w, R, A, S, hr, sub, ub, t, e, k, uk,
    no_codedWitness_of_gap c (_w := w) t e k gap⟩

#print axioms codedDescentAtGap_iff_not_obstruction
#print axioms woodinPointwise_iff_codedDescentAtGap
#print axioms uniformGap_of_gap
#print axioms obstruction_iff_uniformObstruction
#print axioms woodin_iff_no_uniformObstruction
#print axioms cor38_of_no_uniformObstruction
#print axioms cor39_of_no_uniformObstruction
#print axioms exists_no_codedWitness_of_obstruction
end UltimateL.Intro.RankMarker
