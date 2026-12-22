import UltimateL_OldFiber
import UltimateL_CaptureHull
import UltimateL_PrelimAlgebras
import YesMetaZFC.SetTheory.InaccessibleHierarchy

/-!
# Internal covering argument (Lemma 2.12)

Use only families of sets *coded in the model*. The two applications of
δ-completeness are to the rank window V_{sup(X∩δ)} and to X itself. This
avoids assuming any external enumeration of terms or any ultrapower.
The remaining Skolem hypotheses are a witness-selecting Skolem graph
and definability of its one-variable restrictions (see `GraphCodes`).
-/

namespace UltimateL.CoveringInternal

open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Stationary
open UltimateL.Prelim
open UltimateL.CaptureModel

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M}
  {A B X R S U δ ω Y y T G : M.Domain} {k : Kind}
  {r : M.Domain → M.Domain → Prop}

/-- Uniformize over all functions in X, not over arbitrary external
predicates. The dummy value for a non-function is the measure space. -/
theorem simultaneous (C : M.Models ZFC) (measure : FineNormal I δ B S U)
    (smallX : M.CardinalLess I X δ) (smallR : M.CardinalLess I R δ)
    (old : ∀ f, M.mem f X → M.IsSetFunction I f →
      ∀ x, LargeFiber I U f x → M.mem x X) :
    ∃ Q, M.mem Q U ∧ ∀ s, M.mem s Q → ∀ f, M.mem f X → M.IsSetFunction I f →
      ∀ x, M.mem x R → M.PairMember I s x f → M.mem x X := by
  let φ : BinarySchema 2 := {code := closedₛ (.imp (Formula.isFunction 𝒞 (.bound 1))
    (Formula.forallMem .newest (Formula.forallMem (.bound 3)
      (.imp (Formula.orderedPairMem 𝒞 (.bound 1) .newest (.bound 3)) (.mem .newest (.bound 5))))))}
  let e : Env M 2 := ⟨Prelim.push R (fun _ => X), fun _ => X⟩
  have read (f t : M.Domain) :
      φ.denote e f t ↔ M.IsSetFunction I f → ∀ s, M.mem s t → ∀ x, M.mem x R →
        M.PairMember I s x f → M.mem x X := by
    simp only [φ, schema_eval, Formula.satisfies_isFunction_iff I (ZFC.models_zf_l C).1,
      Formula.satisfies_forallMem_iff, Formula.satisfies_imp_iff,
      Formula.satisfies_orderedPairMem_iff I, Formula.satisfies_mem_iff]
    rfl
  have ok (f : M.Domain) (fx : M.mem f X) : ∃ t, M.mem t U ∧ φ.denote e f t := by
    by_cases fn : M.IsSetFunction I f
    · obtain ⟨t, ht, avoid⟩ := measure.avoid_window C smallR
        (fun x _ => old f fx fn x)
      exact ⟨t, ht, (read f t).mpr (fun _ => avoid)⟩
    · exact ⟨S, measure.ultra.1.2.1, (read f S).mpr (fun h => (fn h).elim)⟩
  obtain ⟨F, fn, choice⟩ := ZFC.uniformize_formula_l I C φ e ok
  obtain ⟨Q, hQ, inter⟩ := measure.complete X smallX F fn
  refine ⟨Q, hQ, ?_⟩
  intro s hs f fx hf
  obtain ⟨t, _, edge⟩ := fn.2.2 f fx
  exact (read f t).mp (choice f t edge) hf s (inter f fx t edge s hs)

theorem singleton_small (Z : M.Models ZF) (hw : M.IsOmega ω)
    (above : M.mem ω δ) (card : M.IsCardinal I δ)
    (sing : M.IsSingletonOf Y y) : Small I k ω δ Y := by
  have cnt : M.CardinalLessOrEqual I Y ω := by
    obtain ⟨e, _, he⟩ := hw.1.1
    obtainₛ f, hf, _edge := ⟪x ∈ Y ↦ t ∈ ω | t = e⟫ using I
    refine ⟨f, hf, fun p q _ h j => ?_⟩
    exact ((sing p).mp (hf.input_mem_of_pairMember h)).trans
      ((sing q).mp (hf.input_mem_of_pairMember j)).symm
  cases k with
  | countable => exact cnt
  | full => exact strict_of_bound Z card above cnt

/-- A low output of a Skolem term used in Hull(X∪{s}) is the value at s
of a partial function definable over old parameters. Neither membership
of the output in X nor the end-extension conclusion is a hypothesis. -/
def GraphCodes (I : 𝒞.Interpretation M) (ω A S X δ T G : M.Domain)
    (r : M.Domain → M.Domain → Prop) : Prop :=
  ∀ s Y H, M.mem s S → M.IsSingletonOf Y s → Fc_seed_d I ω A T G X Y H →
    ∀ x, M.mem x H → Low M δ (V_d I) X x →
    ∃ f, definableIn M r A X f ∧ M.IsSetFunction I f ∧ M.PairMember I s x f

variable (C : M.Models ZFC) {a : Parameters M} {D x : M.Domain}
local notation "Z" => ZFC.models_zf_l C
local notation "K" => ZF.modelsKP (ZFC.models_zf_l C)
local notation "J" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))

/-- Measure-one preservation of the cut, for both sizes of approximation.
Here `R` in `simultaneous` is the actual window of the old cut. -/
theorem large_low (data : a.Data J) (strong : M.IsStrongLimitCardinal J a.delta)
    (hx : a.HighCond J X) :
    ∃ Q, M.mem Q a.measure ∧
      ∀ s, M.mem s Q → ∀ f, M.mem f X → M.IsSetFunction J f →
      ∀ i, Low M a.delta (V_d J) X i → M.PairMember J s i f → M.mem i X := by
  have reg := data.regular
  have ord := reg.isCardinal.1
  obtain ⟨d, cut⟩ := cut_exists K a.delta X
  have hd := hx.2.2.cut_mem Z reg data.above cut
  obtain ⟨W, vw⟩ := ZF.v_exists_l J Z (ord.mem hd)
  obtain ⟨μ, hm, hW⟩ := ZFC.inaccessible_level_small_l J C
    data.towerData.omega data.above reg strong hd vw
  obtain ⟨ν, hn, hX⟩ := hx.2.2.has_bound Z ord data.above
  have ux := hx.2.1 a.measure (by simp [Parameters.highNames])
  obtain ⟨Q, hQ, good⟩ := simultaneous C data.measureData
    (strict_of_bound Z reg.isCardinal hn hX) (strict_of_bound Z reg.isCardinal hm hW)
    (fun _ fx fn _ => large_value_old K (v_transitive_l J data.highRank)
      hx.1 data.measureData ux fx fn)
  exact ⟨Q, hQ, fun s hs f fx fn i low => good s hs f fx fn i
    ((cut.low_iff Z ord vw i).mp low)⟩

/-- For almost every s the *actual* least hull of X∪{s} is a valid
condition end-extending X. Its size and elementarity are derived from
`SkolemGraph.seed`, not required of individual hulls. -/
theorem large_seed (data : a.Data J) (strong : M.IsStrongLimitCardinal J a.delta)
    (sk : SkolemGraph J a.omega a.high D T G a.relation)
    (hx : a.HighCond J X)
    (code : GraphCodes J a.omega a.high a.smallPower X a.delta T G a.relation) :
    ∃ Q, M.mem Q a.measure ∧ ∀ s, M.mem s Q →
      ∃ H, a.HighCond J H ∧ EndExt M a.delta (V_d J) H X ∧ M.mem s H := by
  obtain ⟨Q, hQ, good⟩ := large_low C data strong hx
  refine ⟨Q, hQ, ?_⟩
  intro s hs
  have ss := data.measureData.ultra.1.1 Q hQ s hs
  have sa := v_transitive_l J data.highRank a.smallPower
    (data.highInside a.smallPower (by simp [Parameters.highNames])) s ss
  obtain ⟨Y, sing⟩ := KP.exists_singleton K s
  have ya : Sub M Y a.high := fun y hy => ((sing y).mp hy).symm ▸ sa
  obtain ⟨H, seed, cond⟩ := sk.seed C data.towerData.omega data.above data.regular.isCardinal hx
    (singleton_small Z data.towerData.omega data.above data.regular.isCardinal sing) ya
  refine ⟨H, cond, ⟨seed.1, ?_⟩, seed.2.1 s ((sing s).mpr rfl)⟩
  intro i low ih
  obtain ⟨f, df, fn, edge⟩ := code s Y H ss sing seed i ih low
  exact good s hs f (mem_of_definable hx.1 df) fn i low edge

/-- D_x = {H : x belongs to a member of H ∩ P_δ(V_Θ)}. -/
def Covers (M : Structure.{u}) (S x H : M.Domain) : Prop :=
  ∃ s, M.mem s H ∧ M.mem s S ∧ M.mem x s

theorem covers_open (ext : EndExt M δ (V_d I) Y X) (hx : Covers M S x X) :
    Covers M S x Y := by
  obtain ⟨s, hs, h⟩ := hx
  exact ⟨s, ext.1 s hs, h⟩

/-- Lemma 2.12, density of D_x for the actual high conditions. -/
theorem lemma_2_12 (data : a.Data J) (strong : M.IsStrongLimitCardinal J a.delta)
    (sk : SkolemGraph J a.omega a.high D T G a.relation)
    (codes : ∀ X, a.HighCond J X →
      GraphCodes J a.omega a.high a.smallPower X a.delta T G a.relation)
    (xθ : M.mem x a.thetaRank) (hx : a.HighCond J X) :
    ∃ H, a.HighCond J H ∧ EndExt M a.delta (V_d J) H X ∧ Covers M a.smallPower x H := by
  obtain ⟨Q, hQ, good⟩ := large_seed C data strong sk hx (codes X hx)
  obtain ⟨cone, hc, read⟩ := data.measureData.fine x xθ
  obtain ⟨s, hs, hs'⟩ := data.measureData.common hQ hc
  obtain ⟨H, cond, ext, sh⟩ := good s hs
  obtain ⟨sp, xs⟩ := (read s).mp hs'
  exact ⟨H, cond, ext, s, sh, sp, xs⟩

end UltimateL.CoveringInternal
