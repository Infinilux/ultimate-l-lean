import UltimateL_PrelimCollapse
import UltimateL_CaptureZFC
import YesMetaZFC.SetTheory.Collapse.OrdinalParameter
import YesMetaZFC.SetTheory.Card.Aleph.Recursion

/-!
# Poveda 2.14: restriction of the collapse and its ordinal computation

The ambient structure in this file is the extension. All the restrictions,
bijections and injections are sets of that structure. The full branch
requires regularity *in the extension*. In the countable case we isolate
the exact two preservation inputs: no countable cofinal subset of δ,
and that the ground ω₁ still witnesses the successor of ω. We do not
assert that a forcing that collapses δ preserves its regularity.
-/

namespace UltimateL.CollapseHeight

open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open UltimateL.Prelim
open UltimateL.CaptureModel

universe u
variable {M : Structure.{u}} {X B π σ A D T δ d ω ω₁ : M.Domain}
    (Z : M.Models ZF) (c : Collapse M X B π σ)
local notation "K" => ZF.modelsKP Z
local notation "I" => kp_pair_l (ZF.modelsKP Z)

include c in
/-- The collapse induces a genuine internal bijection X ∩ A → π(A),
including when A is not transitive. -/
theorem trace_bijection (pa : Rd_entry_d A D π) (t : Trace M X A T) :
    ∃ f, M.IsRestrictionOf I f π T ∧ M.IsSetBijectionFromTo I f T D := by
  obtain ⟨f, restr⟩ := ZF.exists_restriction Z I π T
  have fn := restr.isSetFunctionFromTo (c.iso.bijection_l K).1.1 t.left
  refine ⟨f, restr, ⟨⟨fn.1, fn.2.1, ?_⟩, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨y, _, edge⟩ := fn.2.2 x hx
    have xy := ((restr.2 x y).mp edge).2
    exact ⟨y, (c.iso.member x A y D xy pa).mp (t.right x hx), edge⟩
  · intro x y z xz yz
    exact c.iso.injective x y z ((restr.2 x z).mp xz).2 ((restr.2 y z).mp yz).2
  · intro y hy
    obtain ⟨x, xy⟩ := c.iso.onto y (c.transitive D (c.iso.function.bound_l pa).2 y hy)
    have xt := (t x).mpr ⟨(c.iso.function.bound_l xy).1, (c.iso.member x A y D xy pa).mpr hy⟩
    exact ⟨x, xt, (restr.2 x y).mpr ⟨xt, xy⟩⟩

include c in
theorem transitive_image (tr : M.TransitiveSet A) (pa : Rd_entry_d A D π) :
    M.TransitiveSet D := by
  intro u hu v hv
  have ub := c.transitive D (c.iso.function.bound_l pa).2 u hu
  obtain ⟨x, xu⟩ := c.iso.onto u ub
  obtain ⟨y, yv⟩ := c.iso.onto v (c.transitive u ub v hv)
  exact (c.iso.member y A v D yv pa).mp (tr x ((c.iso.member x A u D xu pa).mpr hu)
    y ((c.iso.member y x v u yv xu).mpr hv))

include c in
/-- Restrict both graphs of the collapse to the small named algebra.
The collapsed algebra is itself an element of the parent collapse B. -/
theorem restrict_collapse (tr : M.TransitiveSet A) (pa : Rd_entry_d A D π)
    (t : Trace M X A T) :
    M.mem D B ∧ ∃ f g, Collapse M T D f g ∧
      M.IsRestrictionOf I f π T ∧ M.IsRestrictionOf I g σ D := by
  obtain ⟨f, restr, bij⟩ := trace_bijection Z c pa t
  obtain ⟨g, inv, graph⟩ := ZF.exists_inverseBijectionWithPairs Z I bij
  have iso : Mc_iso_d T D f := by
    refine ⟨⟨fn0_of_function_l K bij.1.1, ?_, ?_⟩, bij.1.2⟩
    · intro y hy
      obtain ⟨x, _, edge⟩ := bij.2 y hy
      exact ⟨x, edge⟩
    · intro x y u v xu yv
      exact c.iso.member x y u v ((restr.2 x u).mp xu).2 ((restr.2 y v).mp yv).2
  refine ⟨(c.iso.function.bound_l pa).2, f, g,
    ⟨transitive_image c tr pa, iso, fn0_of_function_l K inv.1.1, graph⟩, restr,
      inv.1.1.1.1, ?_⟩
  intro y x
  constructor
  · intro edge
    exact ⟨inv.1.1.input_mem_of_pairMember edge,
      (c.converse y x).mpr ((restr.2 x y).mp ((graph y x).mp edge)).2⟩
  · rintro ⟨hy, yx⟩
    have xy := (c.converse y x).mp yx
    have xt := (t x).mpr ⟨(c.iso.function.bound_l xy).1, (c.iso.member x A y D xy pa).mpr hy⟩
    exact (graph y x).mpr ((restr.2 x y).mpr ⟨xt, xy⟩)

include Z c in
theorem ordinal_image (ord : M.IsOrdinal δ) (pd : Rd_entry_d δ d π) :
    M.IsOrdinal d ∧ M.MemberSubset d δ :=
  mc_value_ordinal_bound_l (ZF.models_kpi_l Z) ord
    (c.iso.toMc_map_d.canonical_l (ZF.models_kpi_l Z) c.transitive pd)

/-- Cofinality calculated on members of the ambient model. -/
def Cofinal (M : Structure.{u}) (T δ : M.Domain) : Prop :=
  ∀ i, M.mem i δ → ∃ j, M.mem j T ∧ M.mem i j

include Z in
theorem not_small_cofinal {𝒞 : OrderedPairConvention} {J : 𝒞.Interpretation M}
    (reg : M.IsRegularCardinal J δ) (sub : Sub M T δ) (cof : Cofinal M T δ)
    {μ : M.Domain} (hm : M.mem μ δ) : ¬ M.CardinalLessOrEqual J T μ := by
  intro small
  obtain ⟨i, hi, bound⟩ := (ZF.small_subset_bounded_l J Z reg sub hm small).exists_bound
  obtain ⟨j, hj, ij⟩ := cof i hi
  rcases bound j hj with h | h
  · exact KP.mem_irrefl_d K i (h ▸ ij)
  · exact KP.mem_irrefl_d K i ((reg.isCardinal.1.mem hi).transitive j h i ij)

include c in
/-- Full tower case: the cofinal order type cannot be smaller than δ. -/
theorem full_height (reg : M.IsRegularCardinal I δ) (pd : Rd_entry_d δ d π)
    (t : Trace M X δ T) (cof : Cofinal M T δ) : d = δ := by
  obtain ⟨od, sub⟩ := ordinal_image Z c reg.isCardinal.1 pd
  rcases KP.ordinal_trichotomy_l K od reg.isCardinal.1 with h | h | h
  · exact h
  · obtain ⟨f, _, bij⟩ := trace_bijection Z c pd t
    exact (not_small_cofinal Z reg t.right cof h ⟨f, bij.1⟩).elim
  · exact (KP.mem_irrefl_d K δ (sub δ h)).elim

include Z in
theorem successor_of_countable_segments {𝒞 : OrderedPairConvention}
    {J : 𝒞.Interpretation M} (hw : M.IsOmega ω) (od : M.IsOrdinal d)
    (uncount : ¬ M.CardinalLessOrEqual J d ω)
    (segments : ∀ v, M.mem v d → M.CardinalLessOrEqual J v ω) :
    M.IsCardinalSuccessor J d ω := by
  refine ⟨⟨od, ?_⟩, ?_, ?_⟩
  · intro v hv ev
    obtain ⟨f, bij⟩ := Structure.Equinumerous.symm Z J ev
    obtain ⟨g, inj⟩ := segments v hv
    exact uncount (ZF.exists_compositionInjection Z J bij.1 inj)
  · rcases KP.ordinal_trichotomy_l K (hw.isOrdinal K) od with h | h | h
    · subst d
      exact (uncount (ZF.exists_inclusionInjection Z J (fun _ p => p))).elim
    · exact h
    · exact (uncount (ZF.exists_inclusionInjection Z J ((hw.isOrdinal K).transitive d h))).elim
  · intro v card wv
    rcases KP.ordinal_trichotomy_l K od card.1 with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact ((strict_of_bound Z card wv (segments v h)).2 (Structure.Equinumerous.refl Z J v)).elim

include c in
/-- Countable tower case. Only the proper segments are assumed
countable. The whole trace is not, by the preservation input. -/
theorem countable_height (hw : M.IsOmega ω) (ord : M.IsOrdinal δ)
    (succ : M.IsCardinalSuccessor I ω₁ ω) (pd : Rd_entry_d δ d π)
    (t : Trace M X δ T) (cof : Cofinal M T δ)
    (preserved : ∀ A, Sub M A δ → Cofinal M A δ → ¬ M.CardinalLessOrEqual I A ω)
    (segments : ∀ α, M.mem α δ → ∃ Y, Trace M X α Y ∧ M.CardinalLessOrEqual I Y ω) :
    d = ω₁ := by
  have od := (ordinal_image Z c ord pd).1
  have uncount : ¬ M.CardinalLessOrEqual I d ω := by
    rintro ⟨g, ig⟩
    obtain ⟨_, _, bij⟩ := trace_bijection Z c pd t
    exact preserved T t.right cof (ZF.exists_compositionInjection Z I bij.1 ig)
  have all : ∀ v, M.mem v d → M.CardinalLessOrEqual I v ω := by
    intro v hv
    obtain ⟨α, pv⟩ := c.iso.onto v (c.transitive d (c.iso.function.bound_l pd).2 v hv)
    have ha := (c.iso.member α δ v d pv pd).mpr hv
    obtain ⟨Y, ty, g, ig⟩ := segments α ha
    obtain ⟨f, _, bij⟩ := trace_bijection Z c pv ty
    obtain ⟨_, inv⟩ := Structure.Equinumerous.symm Z I ⟨f, bij⟩
    exact ZF.exists_compositionInjection Z I inv.1 ig
  exact Structure.IsCardinalSuccessor.eq (successor_of_countable_segments Z hw od uncount all) succ

end UltimateL.CollapseHeight
