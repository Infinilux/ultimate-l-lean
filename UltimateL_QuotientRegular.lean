import UltimateL_SideDistributive
import UltimateL_QuotientHeight
import YesMetaZFC.SetTheory.Card.Cofinality.Existence
import YesMetaZFC.SetTheory.Card.Cofinality.RangeBound

/-!
# Poveda 2.14: both height computations in the actual forcing extension

For the full kind, a shorter cofinal map into e(δ) would come from a
ground function on a shorter ordinal by distributivity at that ordinal.
Its ground range has a strict bound in δ, a contradiction. Thus e(δ)
is regular in the extension. No preservation assumption is made here.
-/
namespace UltimateL.CoveringInternal

open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Prelim
open UltimateL.CaptureModel

universe u
variable {M : Structure.{u}} (C : M.Models ZFC) {a : Parameters M} {P R D T G : M.Domain}
  {K : M.Domain → Prop}
local notation "Z" => ZFC.models_zf_l C
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))
local notation "E" => extension_l M (ZFC.models_zf_l C) P R P K

theorem SideFacts.preserves_delta (data : a.Data I) (side : SideFacts C a P R)
    (gen : Generic_d M P R P K) (kind : a.kind = .full)
    (e : M.Domain → (E).Domain)
    (old : ∀ x, Gval_d M P R P K x (e x))
    (inj : Function.Injective e)
    (full : ∀ x y, (E).mem y (e x) ↔ ∃ t, M.mem t x ∧ e t = y) :
    (E).IsRegularCardinal (kp_pair_l (ZF.modelsKP (preserves_zf_l (side.forcing) Z gen)))
      (e a.delta) := by
  have O := side.forcing
  have n := preserves_zf_l O Z gen
  let J := kp_pair_l (ZF.modelsKP n)
  have lim := (image_limit_kp_iff_l (N := E) e inj full (ZF.modelsKP Z)
    (ZF.modelsKP n)).mp data.regular.isLimitOrdinal
  obtain ⟨κ, cof⟩ := ZF.cofinality_exists_l J n lim
  rcases cof.minimal (lim.hasCofinalOrdinalSequence_self n J) with eq | short
  · subst κ
    exact cof
  obtain ⟨μ, hm, rfl⟩ := (full _ _).mp short
  obtain ⟨F, hF⟩ := cof.hasCofinalSequence
  obtain ⟨p, hp⟩ := gen.inhabited
  obtain ⟨e', h', _, _⟩ := check_map_l O Z gen hp
  have same : e' = e := funext fun x => (gval_check_map_l O Z gen hp e' h' x _).mp (old x)
  subst e'
  obtain ⟨g, hg, gf⟩ := no_new_functions_l O Z gen
    (side.distributive C data kind hm) hp e h' full hF.isSetFunctionFromTo
  obtain ⟨β, hb, bound⟩ := ZF.ord_range_bound_l I Z data.regular hm
    (ZF.exists_inclusionInjection Z I (fun _ h => h)) hg
  obtain ⟨A, range, un⟩ := hF.isLimit.2.2
  have eb := (image_member_l (N := E) e inj full).mpr hb
  obtain ⟨y, hy, by'⟩ := (un _).mp eb
  obtain ⟨i, iy⟩ := (range y).mp hy
  rw [← gf] at iy
  obtain ⟨_, x, ix, _, rfl⟩ := (image_entries_l (N := E) e full hg.1.1 i y).mp iy
  have xb := (image_member_l (N := E) e inj full).mpr (bound.output_mem_of_pairMember ix)
  exact (KP.mem_irrefl_d (ZF.modelsKP n) (e β) ((lim.1.mem eb).transitive _ xb _ by')).elim

theorem Side.preserves_delta (data : a.Data I) (side : Side a I P R)
    (gen : Generic_d M P R P K) (kind : a.kind = .full)
    (e : M.Domain → (E).Domain)
    (old : ∀ x, Gval_d M P R P K x (e x))
    (inj : Function.Injective e)
    (full : ∀ x y, (E).mem y (e x) ↔ ∃ t, M.mem t x ∧ e t = y) :
    (E).IsRegularCardinal (kp_pair_l (ZF.modelsKP (preserves_zf_l (side.cond_order C) Z gen)))
      (e a.delta) :=
  (side.facts C).preserves_delta C data gen kind e old inj full

/-- The named low rank is an element of the middle collapse, and
π(e δ) is e(δ) for the full side forcing and e(ω₁) for the countable one.
The internal identification of the low rank hierarchy is not asserted. -/
theorem lemma_2_14_heights (data : a.Data I) (strong : M.IsStrongLimitCardinal I a.delta)
    (sk : SkolemGraph I a.omega a.high D T G a.relation)
    (codes : ∀ X, a.HighCond I X →
      GraphCodes I a.omega a.high a.smallPower X a.delta T G a.relation)
    (side : Side a I P R) (gen : Generic_d M P R P K) :
    ∃ (e : M.Domain → (E).Domain) (U Y B π σ d : (E).Domain) (ω₁ : M.Domain),
      (∀ x, Gval_d M P R P K x (e x)) ∧
      CollapsedSide (N := E) a K e U Y B π σ d ∧
      M.IsCardinalSuccessor I ω₁ a.omega ∧
      (E).IsCardinalSuccessor (kp_pair_l (ZF.modelsKP (preserves_zf_l (side.cond_order C) Z gen)))
        (e ω₁) (e a.omega) ∧
      (a.kind = .countable → d = e ω₁) ∧
      (a.kind = .full → d = e a.delta) := by
  obtain ⟨e, U, Y, B, π, σ, d, ω₁, old, facts, h₁, h₂, count, full⟩ :=
    quotient_heights C data strong sk codes side gen
  exact ⟨e, U, Y, B, π, σ, d, ω₁, old, facts, h₁, h₂, count, fun kind =>
    full (side.preserves_delta C data gen kind e old facts.inj facts.full)⟩

end UltimateL.CoveringInternal
