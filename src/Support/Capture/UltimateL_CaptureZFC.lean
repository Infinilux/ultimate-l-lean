import UltimateL_PrelimZFC
import UltimateL_CaptureModel
import YesMetaZFC.SetTheory.FinitarySmall

/-!
# Poveda Lemma 2.7 over an actual YesMetaZFC model

For a nonempty internally small directed family of side conditions,
the union exists in the model, satisfies the same size bound and the same
elementarity and named-parameter conditions, and is a common end extension.
No union, closure certificate, cutoff or hull is assumed as an input.
-/

namespace UltimateL.CaptureModel
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open UltimateL.Prelim

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M}
    {k : Kind} {ω δ X Y A D J μ : M.Domain} {r : M.Domain → M.Domain → Prop}
    {names : List M.Domain}

theorem strict_of_bound (Z : M.Models ZF) (card : M.IsCardinal I δ)
    (hμ : M.mem μ δ) (h : M.CardinalLessOrEqual I X μ) : M.CardinalLess I X δ := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨g, hg⟩ := ZF.exists_inclusionInjection Z I (card.1.transitive μ hμ)
  refine ⟨ZF.exists_compositionInjection Z I hf hg, ?_⟩
  intro eq
  obtain ⟨u, hu⟩ := Structure.Equinumerous.symm Z I eq
  exact card.2 μ hμ (ZF.equinumerous_of_cardinalLessOrEqual Z I ⟨g, hg⟩
    (ZF.exists_compositionInjection Z I hu.1 hf))

/-- Both cardinal estimates are derived from the internal injections. -/
theorem small_union (C : M.Models ZFC) (hw : M.IsOmega ω)
    (above : M.mem ω δ) (reg : M.IsRegularCardinal I δ)
    (hD : Small I k ω δ D) (un : M.IsUnionOf J D)
    (size : ∀ X, M.mem X D → Small I k ω δ X) : Small I k ω δ J := by
  cases k with
  | full =>
    let Z := ZFC.models_zf_l C
    obtain ⟨a, ha, h⟩ := hD.has_bound Z reg.isCardinal.1 above
    obtain ⟨b, hb, hj⟩ := ZFC.regular_small_union_l I C hw above reg ha h un
      (fun X hx => (size X hx).has_bound Z reg.isCardinal.1 above)
    exact strict_of_bound Z reg.isCardinal hb hj
  | countable => exact ZFC.countable_union_l I C hw hD un size

/-- Full and countable versions of Lemma 2.7 for the predicate XCond
on internal objects. D is an actual set in M. `Elem` ranges over standard
formulas in the two-relation language, not arbitrary nonstandard codes. -/
theorem lemma_2_7 (C : M.Models ZFC) (hw : M.IsOmega ω)
    (above : M.mem ω δ) (reg : M.IsRegularCardinal I δ)
    (hD : Small I k ω δ D) (ne : ∃ X, M.mem X D)
    (dir : DirectedOn M δ (V_d I) D)
    (all : ∀ X, M.mem X D → XCond I k ω δ r A names X) :
    ∃ J, M.IsUnionOf J D ∧ XCond I k ω δ r A names J ∧
      ∀ X, M.mem X D → EndExt M δ (V_d I) J X := by
  obtain ⟨U, un⟩ := KP.exists_union (ZF.modelsKP (ZFC.models_zf_l C)) D
  have hsmall := small_union C hw above reg hD un (fun X hx => (all X hx).2.2)
  have elem := dir.elementary_union ne un (fun X hx => (all X hx).1)
  have bound := fun X hx => dir.bound un (X := X) hx
  obtain ⟨X, hx⟩ := ne
  exact ⟨U, un, ⟨elem, fun x h => (bound X hx).1 x ((all X hx).2.1 x h), hsmall⟩, bound⟩

/-- If the forcing is represented internally by a carrier P, this is the
usual quantifier pattern of directed closure for that carrier. -/
theorem directed_closed_carrier {P : M.Domain} (C : M.Models ZFC)
    (hw : M.IsOmega ω) (above : M.mem ω δ) (reg : M.IsRegularCardinal I δ)
    (carrier : ∀ X, M.mem X P ↔ XCond I k ω δ r A names X)
    (hD : Small I k ω δ D) (ne : ∃ X, M.mem X D)
    (inside : Sub M D P) (dir : DirectedOn M δ (V_d I) D) :
    ∃ J, M.mem J P ∧ ∀ X, M.mem X D → EndExt M δ (V_d I) J X := by
  obtain ⟨J, _, hj, h⟩ := lemma_2_7 C hw above reg hD ne dir
    (fun X hx => (carrier X).mp (inside X hx))
  exact ⟨J, (carrier J).mpr hj, h⟩

end UltimateL.CaptureModel

