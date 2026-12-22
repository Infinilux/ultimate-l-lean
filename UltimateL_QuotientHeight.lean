import UltimateL_GenericSegments
import YesMetaZFC.Model.Forcing.Closed.Extension

/-!
# Collapse inside the actual quotient extension

This proves the countable case of the ordinal computation in 2.14
from the data needed for 2.12 and an internally represented side forcing.
Countable closure, preservation of ω₁, absence of countable cofinal sets
in δ, cofinality of the model trace and countability of its proper
segments are all derived. For the full case the last clause isolates
the remaining preservation issue: regularity at the image of δ.

The small rank set is identified here as π of the old smaller rank,
not yet by the collapsed model's internal hierarchy formula.
-/

namespace UltimateL.CoveringInternal

open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Prelim
open UltimateL.CaptureModel

universe u v
variable {M : Structure.{u}} {N : Structure.{v}} {𝒞 : OrderedPairConvention}

theorem hartogs_omega (Z : N.Models ZF) {J : 𝒞.Interpretation N}
    {ω ω₁ : N.Domain} (hw : N.IsOmega ω) (h : N.IsHartogsNumber J ω₁ ω) :
    N.IsCardinalSuccessor J ω₁ ω :=
  CollapseHeight.successor_of_countable_segments Z hw h.1
    (fun small => KP.mem_irrefl_d (ZF.modelsKP Z) ω₁ ((h.2 ω₁ h.1).mpr small))
    (fun i hi => (h.2 i (h.1.mem hi)).mp hi)

variable (C : M.Models ZFC) {a : Parameters M} {P R D T G : M.Domain}
    {K : M.Domain → Prop}
local notation "Z" => ZFC.models_zf_l C
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))
local notation "E" => extension_l M (ZFC.models_zf_l C) P R P K

/-- All claims in this structure are *outputs* of quotient_heights. -/
structure CollapsedSide (a : Parameters M) (K : M.Domain → Prop)
    (e : M.Domain → N.Domain) (U Y B π σ d : N.Domain) : Prop where
  inj : Function.Injective e
  full : ∀ x y, N.mem y (e x) ↔ ∃ t, M.mem t x ∧ e t = y
  realized : RealizesUnion M N e K U
  middle : Trace N U (e a.thetaRank) Y
  elementary : Elem N (imageRel M N e a.relation) (e a.thetaRank) Y
  collapse : Collapse N Y B π σ
  height : Rd_entry_d (e a.delta) d π
  subset : N.MemberSubset d (e a.delta)
  lower : ∃ L W f g, Trace N U (e a.low) L ∧ Trace N Y (e a.low) L ∧
    Rd_entry_d (e a.low) W π ∧ N.mem W B ∧ Collapse N L W f g ∧
    (∀ x y, Rd_entry_d x y f ↔ N.mem x L ∧ Rd_entry_d x y π) ∧
    (∀ y x, Rd_entry_d y x g ↔ N.mem y W ∧ Rd_entry_d y x σ)

theorem quotient_heights_on (data : a.Data I) (cof : Above a K)
    (side : SideFacts C a P R) (gen : Generic_d M P R P K) :
    ∃ (e : M.Domain → (E).Domain) (U Y B π σ d : (E).Domain) (ω₁ : M.Domain),
      (∀ x, Gval_d M P R P K x (e x)) ∧
      CollapsedSide (N := E) a K e U Y B π σ d ∧
      M.IsCardinalSuccessor I ω₁ a.omega ∧
      (E).IsCardinalSuccessor (kp_pair_l (ZF.modelsKP (preserves_zf_l (side.forcing) Z gen)))
        (e ω₁) (e a.omega) ∧
      (a.kind = .countable → d = e ω₁) ∧
      ((E).IsRegularCardinal (kp_pair_l (ZF.modelsKP (preserves_zf_l (side.forcing) Z gen)))
        (e a.delta) → d = e a.delta) := by
  have O := side.forcing
  have n := preserves_zf_l O Z gen
  have hw := data.towerData.omega
  obtain ⟨p, hp⟩ := gen.inhabited
  obtain ⟨_, e, checks, full, inj, we, _, _, _, _, preserve, _, bound⟩ :=
    closed_extension_l O C gen hw (side.closed data) hp
  have old (x : M.Domain) : Gval_d M P R P K x (e x) :=
    (gval_check_map_l O Z gen hp e checks x _).mpr rfl
  obtain ⟨U, hU⟩ := quotient_union_on C side gen e full old
  obtain ⟨Y, hy⟩ := KP.intersection_exists_d (ZF.modelsKP n) U (e a.thetaRank)
  have eh := elementary_middle_on C (N := E) inj full data side gen hU hy
  have tr := transitive_image (N := E) full (v_transitive_l I data.middleRank)
  obtain ⟨B, π, σ, c⟩ := eh.collapse n tr
  obtain ⟨dy, ly⟩ := middle_named_on C (N := E) inj full data side gen hU hy
  obtain ⟨d, _, pd⟩ := c.iso.function.2.1 _ dy
  have od := image_ordinal_l (N := E) e inj full Z.1 (internal_foundation_l O Z gen)
    data.regular.isCardinal.1
  obtain ⟨H, hh⟩ := KP.intersection_exists_d (ZF.modelsKP n) Y (e a.delta)
  have hc := middle_cofinal (N := E) inj full hU hy hh cof
  obtain ⟨ω₁, one⟩ := ZF.exists_hartogsNumber Z I a.omega
  have oneG := hartogs_omega n we (preserve ω₁ one)
  refine ⟨e, U, Y, B, π, σ, d, ω₁, old,
    ⟨inj, full, hU, hy, eh, c, pd, (CollapseHeight.ordinal_image n c od pd).2, ?_⟩,
    hartogs_omega Z hw one, oneG, ?_,
    fun reg => CollapseHeight.full_height n c reg pd hh hc⟩
  · obtain ⟨L, hl⟩ := KP.intersection_exists_d (ZF.modelsKP n) Y (e a.low)
    obtain ⟨W, _, lw⟩ := c.iso.function.2.1 _ ly
    obtain ⟨wb, f, g, cg, fg, gg⟩ := CollapseHeight.restrict_collapse n c
      (transitive_image (N := E) full (v_transitive_l I data.lowRank)) lw hl
    exact ⟨L, W, f, g, lower_trace C (N := E) inj full data hy hl, hl, lw, wb, cg, fg.2, gg.2⟩
  · intro kind
    refine CollapseHeight.countable_height n c we od oneG pd hh hc ?_
      (countable_segments_on C (N := E) inj full n data kind side gen cof hU hy)
    intro A sub unbounded small
    obtain ⟨β, hb, cap⟩ := bound a.delta a.delta data.regular data.above A sub small
    have bd := (image_member_l (N := E) e inj full).mpr hb
    obtain ⟨x, hx, bx⟩ := unbounded _ bd
    exact KP.mem_irrefl_d (ZF.modelsKP n) (e β) ((od.mem bd).transitive x (cap x hx) _ bx)

theorem quotient_heights (data : a.Data I) (strong : M.IsStrongLimitCardinal I a.delta)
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
      ((E).IsRegularCardinal (kp_pair_l (ZF.modelsKP (preserves_zf_l (side.cond_order C) Z gen)))
        (e a.delta) → d = e a.delta) :=
  quotient_heights_on C data (corollary_2_13 C data strong sk codes side gen) (side.facts C) gen

end UltimateL.CoveringInternal
