import UltimateL_PrelimZFC
import YesMetaZFC.SetTheory.Filter.Extension
import YesMetaZFC.SetTheory.CollectionChoice

/-!
# The measure in Notation 2.3

All families used below, including the family supplied to completeness and
normality, are functions coded by *sets in M*. There is no passage from
internal completeness to completeness over arbitrary external predicates.
-/

namespace UltimateL.Prelim

open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project

universe u

variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- The members of S are exactly the <δ-sized subsets of A in M. -/
def SmallPower (δ A S : M.Domain) : Prop :=
  ∀ y, M.mem y S ↔ Sub M y A ∧ M.CardinalLess I y δ

theorem smallPower_exists (zf : M.Models ZF) (δ A : M.Domain) :
    ∃ S, SmallPower I δ A S := by
  obtain ⟨P, hp⟩ := ZF.exists_powerSet zf A
  let φ : UnarySchema 1 := {code := closedₛ Formula.cardinalLess 𝒞 .newest (.bound 1)}
  let e : Env M 1 := ⟨fun _ => δ, fun _ => δ⟩
  have read (y : M.Domain) : φ.denote e y ↔ M.CardinalLess I y δ := by
    simp only [φ, schema_eval, Formula.satisfies_cardinalLess_iff I zf.1]
    rfl
  obtain ⟨S, hs⟩ := ZF.separation_exists_d zf φ e P
  exact ⟨S, fun y => (hs y).trans (and_congr (hp y) (read y))⟩

/-- A δ-complete fine normal ultrafilter on P_δ(A), as assumed in 2.3.
Completeness and the diagonal intersection property use refinements in U;
upward closure then gives the actual intersections whenever represented. -/
structure FineNormal (δ A S U : M.Domain) : Prop where
  space : SmallPower I δ A S
  ultra : FilterZF.Maximal_d (ℳ := M) S U
  fine : ∀ x, M.mem x A → ∃ T, M.mem T U ∧ ∀ y, M.mem y T ↔ M.mem y S ∧ M.mem x y
  complete : ∀ J, M.CardinalLess I J δ → ∀ F, M.IsSetFunctionFromTo I F J U →
    ∃ R, M.mem R U ∧ ∀ i, M.mem i J → ∀ t, M.PairMember I i t F → Sub M R t
  normal : ∀ F, M.IsSetFunctionFromTo I F A U →
    ∃ R, M.mem R U ∧ ∀ y, M.mem y R → ∀ i, M.mem i y →
      ∀ t, M.PairMember I i t F → M.mem y t

variable {I} {δ A S U T B X Y : M.Domain}

/-- Closure of P_δ(A) under intersection with any ground-model set. -/
theorem SmallPower.trace (sp : SmallPower I δ A S) (zf : M.Models ZF)
    (hx : M.mem X S) (tr : Trace M X B Y) : M.mem Y S := by
  obtain ⟨sub, size⟩ := (sp X).mp hx
  have h : Small I .full δ δ X := size
  exact (sp Y).mpr ⟨tr.left.trans sub, h.mono zf tr.left⟩

theorem FineNormal.common (h : FineNormal I δ A S U)
    (hx : M.mem X U) (hy : M.mem Y U) : ∃ z, M.mem z X ∧ M.mem z Y := by
  obtain ⟨R, hr, rx, ry⟩ := h.ultra.1.2.2.2 X Y hx hy
  obtain ⟨z, hz⟩ := h.ultra.2.1 R hr
  exact ⟨z, rx z hz, ry z hz⟩

theorem FineNormal.complement (h : FineNormal I δ A S U) (zf : M.Models ZF)
    (ts : Sub M T S) (nt : ¬ M.mem T U) :
    ∃ C, M.mem C U ∧ ∀ x, M.mem x C ↔ M.mem x S ∧ ¬ M.mem x T := by
  obtain ⟨P, hp⟩ := ZF.exists_powerSet zf S
  obtain ⟨C, hc⟩ := KP.difference_exists_d (ZF.modelsKP zf) T S
  exact ⟨C, (FilterZF.maximal_decides_d (ZF.modelsKP zf) hp h.ultra ts hc).resolve_left nt, hc⟩

/-- Every old small set is covered on a measure-one set of approximations.
The function indexing the cones is constructed by internal uniformization. -/
theorem FineNormal.covers (h : FineNormal I δ A S U) (z : M.Models ZFC)
    (hx : M.mem X S) : ∃ R, M.mem R U ∧ ∀ y, M.mem y R → Sub M X y := by
  obtain ⟨xa, small⟩ := (h.space X).mp hx
  let φ : BinarySchema 0 := {code := closedₛ Formula.forallMem .newest (.mem (.bound 2) .newest)}
  let e : Env M 0 := ⟨Fin.elim0, fun _ => X⟩
  have read (i t : M.Domain) : φ.denote e i t ↔ ∀ y, M.mem y t → M.mem i y := by
    simp only [φ, schema_eval, Formula.satisfies_forallMem_iff, Formula.satisfies_mem_iff]
    rfl
  have existsCone (i : M.Domain) (hi : M.mem i X) : ∃ t, M.mem t U ∧ φ.denote e i t := by
    obtain ⟨t, ht, cone⟩ := h.fine i (xa i hi)
    exact ⟨t, ht, (read i t).mpr (fun y hy => ((cone y).mp hy).2)⟩
  obtain ⟨F, fn, cones⟩ := ZFC.uniformize_formula_l I z φ e existsCone
  obtain ⟨R, hr, inter⟩ := h.complete X small F fn
  refine ⟨R, hr, ?_⟩
  intro y hy i hi
  obtain ⟨t, _, hit⟩ := fn.2.2 i hi
  exact (read i t).mp (cones i t hit) y (inter i hi t hit y hy)

/-- One may simultaneously require a large set T and coverage of X. -/
theorem FineNormal.cover_point (h : FineNormal I δ A S U) (z : M.Models ZFC)
    (hx : M.mem X S) (ht : M.mem T U) :
    ∃ y, M.mem y S ∧ M.mem y T ∧ Sub M X y := by
  obtain ⟨R, hr, cov⟩ := h.covers z hx
  obtain ⟨y, hy, hyr⟩ := h.common ht hr
  exact ⟨y, h.ultra.1.1 T ht y hy, hy, cov y hyr⟩

/-- There is a measure-one subset on which the coded graph f takes value x. -/
def LargeFiber (I : 𝒞.Interpretation M) (U f x : M.Domain) : Prop :=
  ∃ T, M.mem T U ∧ ∀ y, M.mem y T → M.PairMember I y x f

variable {f x w : M.Domain}

theorem FineNormal.unique_fiber (h : FineNormal I δ A S U)
    (fn : M.IsSetFunction I f) (hx : LargeFiber I U f x) (hw : LargeFiber I U f w) :
    x = w := by
  obtain ⟨T, ht, tx⟩ := hx
  obtain ⟨R, hr, rw⟩ := hw
  obtain ⟨y, hy, hy'⟩ := h.common ht hr
  exact fn.2 y x w (tx y hy) (rw y hy')

theorem FineNormal.avoid (h : FineNormal I δ A S U)
    (zf : M.Models ZF) (bad : ¬ LargeFiber I U f x) :
    ∃ T, M.mem T U ∧ ∀ y, M.mem y T → ¬ M.PairMember I y x f := by
  let φ : UnarySchema 2 := {code := closedₛ Formula.orderedPairMem 𝒞 .newest (.bound 1) (.bound 2)}
  let e : Env M 2 := ⟨push x (fun _ => f), fun _ => f⟩
  have read (y : M.Domain) : φ.denote e y ↔ M.PairMember I y x f := by
    simp only [φ, schema_eval, Formula.satisfies_orderedPairMem_iff I]
    rfl
  obtain ⟨F, hf⟩ := ZF.separation_exists_d zf φ e S
  have notLarge : ¬ M.mem F U :=
    fun u => bad ⟨F, u, fun y hy => (read y).mp ((hf y).mp hy).2⟩
  obtain ⟨C, hc, eq⟩ := h.complement zf (fun y hy => ((hf y).mp hy).1) notLarge
  refine ⟨C, hc, fun y hy pair => ?_⟩
  obtain ⟨ys, ny⟩ := (eq y).mp hy
  exact ny ((hf y).mpr ⟨ys, (read y).mpr pair⟩)

/-- A coded version of the one-window measure argument in Lemma 2.12.
For every old small window B, no new value of f in B occurs on a large set,
provided that all large fibers in the window already have an old value. -/
theorem FineNormal.avoid_window (h : FineNormal I δ A S U)
    (z : M.Models ZFC) (small : M.CardinalLess I B δ)
    (old : ∀ i, M.mem i B → LargeFiber I U f i → M.mem i X) :
    ∃ R, M.mem R U ∧ ∀ y, M.mem y R → ∀ i, M.mem i B → M.PairMember I y i f → M.mem i X := by
  let φ : BinarySchema 2 := {code := closedₛ (Formula.forallMem .newest
    (.imp (Formula.orderedPairMem 𝒞 .newest (.bound 2) (.bound 3)) (.mem (.bound 2) (.bound 4))))}
  let e : Env M 2 := ⟨push f (fun _ => X), fun _ => X⟩
  have read (i t : M.Domain) :
      φ.denote e i t ↔ ∀ y, M.mem y t → M.PairMember I y i f → M.mem i X := by
    simp only [φ, schema_eval, Formula.satisfies_forallMem_iff, Formula.satisfies_imp_iff,
      Formula.satisfies_orderedPairMem_iff I, Formula.satisfies_mem_iff]
    rfl
  have ok (i : M.Domain) (hi : M.mem i B) : ∃ t, M.mem t U ∧ φ.denote e i t := by
    by_cases pos : LargeFiber I U f i
    · exact ⟨S, h.ultra.1.2.1, (read i S).mpr (fun _ _ _ => old i hi pos)⟩
    obtain ⟨t, ht, avoid⟩ := h.avoid (ZFC.models_zf_l z) pos
    exact ⟨t, ht, (read i t).mpr (fun y hy pair => (avoid y hy pair).elim)⟩
  obtain ⟨F, fn, choice⟩ := ZFC.uniformize_formula_l I z φ e ok
  obtain ⟨R, hr, inter⟩ := h.complete B small F fn
  refine ⟨R, hr, ?_⟩
  intro y hy i hi pair
  obtain ⟨t, _, edge⟩ := fn.2.2 i hi
  exact (read i t).mp (choice i t edge) y (inter i hi t edge y hy) pair

/-- Normality in pressing-down form, derived from the internal diagonal
intersection property. The regressive case only needs totality on T. -/
theorem FineNormal.press_down (h : FineNormal I δ A S U)
    (z : M.Models ZFC) (ht : M.mem T U)
    (regressive : ∀ y, M.mem y T → ∃ i, M.mem i y ∧ M.PairMember I y i f) :
    ∃ i, M.mem i A ∧ LargeFiber I U f i := by
  apply Classical.byContradiction
  intro none
  let φ : BinarySchema 1 := {code := closedₛ (Formula.forallMem .newest
    (.neg (Formula.orderedPairMem 𝒞 .newest (.bound 2) (.bound 3))))}
  let e : Env M 1 := ⟨fun _ => f, fun _ => f⟩
  have read (i t : M.Domain) : φ.denote e i t ↔ ∀ y, M.mem y t → ¬ M.PairMember I y i f := by
    simp only [φ, schema_eval, Formula.satisfies_forallMem_iff, Formula.satisfies_neg_iff,
      Formula.satisfies_orderedPairMem_iff I]
    rfl
  have ok (i : M.Domain) (hi : M.mem i A) : ∃ t, M.mem t U ∧ φ.denote e i t := by
    have bad : ¬ LargeFiber I U f i := fun pos => none ⟨i, hi, pos⟩
    obtain ⟨t, mem, avoid⟩ := h.avoid (ZFC.models_zf_l z) bad
    exact ⟨t, mem, (read i t).mpr avoid⟩
  obtain ⟨F, fn, choice⟩ := ZFC.uniformize_formula_l I z φ e ok
  obtain ⟨R, hr, diag⟩ := h.normal F fn
  obtain ⟨y, hyr, hyt⟩ := h.common hr ht
  obtain ⟨i, hi, edge⟩ := regressive y hyt
  have ia := ((h.space y).mp (h.ultra.1.1 T ht y hyt)).1 i hi
  obtain ⟨t, _, it⟩ := fn.2.2 i ia
  exact (read i t).mp (choice i t it) y (diag y hyr i hi t it) edge

end UltimateL.Prelim
