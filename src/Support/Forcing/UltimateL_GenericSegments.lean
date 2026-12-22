import UltimateL_UnionElementary
import UltimateL_CollapseHeight

/-!
# The proper initial segments in Lemma 2.14

Localize the segment below α to a single member of the generic filter.
In the countable branch this gives an *old* countable set. Pass its
actual injection into ω to the extension; do not assume countability
of the external union.
-/

namespace UltimateL.CoveringInternal

open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Prelim
open UltimateL.CaptureModel

universe u v
variable {M : Structure.{u}} {N : Structure.{v}}
  (C : M.Models ZFC) {a : Parameters M} {P R D T G : M.Domain} {K : M.Domain → Prop}
local notation "Z" => ZFC.models_zf_l C
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))

/-- Convenient form of the strict cofinality conclusion of 2.13. -/
def Above (a : Parameters M) (K : M.Domain → Prop) : Prop :=
  ∀ α, M.mem α a.delta →
    ∃ d, unionK M K d ∧ M.mem d a.thetaRank ∧ M.mem d a.delta ∧ M.mem α d

theorem delta_below (data : a.Data I) : M.mem a.delta a.thetaRank :=
  ZF.v_ordinal_mem_l I Z data.middleRank (data.thetaRegular.isCardinal.1.transitive
    a.lowHeight data.thetaAbove a.delta (data.toRankData.delta_low Z))

theorem local_segment_on (data : a.Data I) (side : SideFacts C a P R)
    (gen : Generic_d M P R P K) (cof : Above a K)
    (α : M.Domain) (ha : M.mem α a.delta) :
    ∃ X, K X ∧ ∀ β, M.mem β α → (unionK M K β ↔ M.mem β X) := by
  obtain ⟨d, ⟨X, hx, dx⟩, _, dd, ad⟩ := cof α ha
  have od := data.regular.isCardinal.1.mem dd
  obtain ⟨W, vw⟩ := ZF.v_exists_l I Z od
  refine ⟨X, hx, ?_⟩
  intro β ba
  constructor
  · rintro ⟨Y, hy, by'⟩
    obtain ⟨L, _, lx, ly⟩ := gen.directed X Y hx hy
    have low : Low M a.delta (V_d I) X β :=
      ⟨d, dx, dd, W, vw, ZF.v_ordinal_mem_l I Z vw (od.transitive α ad β ba)⟩
    exact ((side.order L X).mp lx).2.2.2 β low (((side.order L Y).mp ly).2.2.1 β by')
  · exact fun bx => ⟨X, hx, bx⟩

theorem local_segment (data : a.Data I) (side : Side a I P R)
    (gen : Generic_d M P R P K) (cof : Above a K)
    (α : M.Domain) (ha : M.mem α a.delta) :
    ∃ X, K X ∧ ∀ β, M.mem β α → (unionK M K β ↔ M.mem β X) :=
  local_segment_on C data (side.facts C) gen cof α ha

section Extension
variable {e : M.Domain → N.Domain}
    (inj : Function.Injective e)
    (full : ∀ a y, N.mem y (e a) ↔ ∃ c, M.mem c a ∧ e c = y)
    {U Y L H : N.Domain}
include inj full

theorem middle_named_on (data : a.Data I) (side : SideFacts C a P R)
    (gen : Generic_d M P R P K) (hU : RealizesUnion M N e K U)
    (hy : Trace N U (e a.thetaRank) Y) :
    N.mem (e a.delta) Y ∧ N.mem (e a.low) Y := by
  obtain ⟨p, hp⟩ := gen.inhabited
  have hx := side.sound p (gen.proper p hp).1
  have hd := hx.2.1 a.delta (by simp [Parameters.highNames])
  have hl := hx.named_low data.toRankData
  have lt := ZF.v_mem_l I Z data.lowRank data.middleRank data.thetaAbove
  exact ⟨(hy _).mpr ⟨(hU _).mpr ⟨_, ⟨p, hp, hd⟩, rfl⟩, (image_member_l e inj full).mpr
    (delta_below C data)⟩, (hy _).mpr ⟨(hU _).mpr ⟨_, ⟨p, hp, hl⟩, rfl⟩,
      (image_member_l e inj full).mpr lt⟩⟩

theorem middle_named (data : a.Data I) (side : Side a I P R)
    (gen : Generic_d M P R P K) (hU : RealizesUnion M N e K U)
    (hy : Trace N U (e a.thetaRank) Y) :
    N.mem (e a.delta) Y ∧ N.mem (e a.low) Y :=
  middle_named_on C inj full data (side.facts C) gen hU hy

theorem middle_cofinal (hU : RealizesUnion M N e K U)
    (hy : Trace N U (e a.thetaRank) Y) (hh : Trace N Y (e a.delta) H)
    (cof : Above a K) : CollapseHeight.Cofinal N H (e a.delta) := by
  intro z hz
  obtain ⟨α, ha, rfl⟩ := (full _ _).mp hz
  obtain ⟨d, du, dt, dd, ad⟩ := cof α ha
  have dy := (hy _).mpr ⟨(hU _).mpr ⟨_, du, rfl⟩, (image_member_l e inj full).mpr dt⟩
  exact ⟨e d, (hh _).mpr ⟨dy, (image_member_l e inj full).mpr dd⟩,
    (image_member_l e inj full).mpr ad⟩

theorem lower_trace (data : a.Data I)
    (hy : Trace N U (e a.thetaRank) Y) (hl : Trace N Y (e a.low) L) :
    Trace N U (e a.low) L := by
  have lt := ZF.v_mem_l I Z data.lowRank data.middleRank data.thetaAbove
  exact hy.trans hl ((image_subset_iff_l e inj full).mpr
    ((v_transitive_l I data.middleRank).memberSubset lt))

theorem countable_segments_on (n : N.Models ZF) (data : a.Data I)
    (kind : a.kind = .countable) (side : SideFacts C a P R)
    (gen : Generic_d M P R P K) (cof : Above a K)
    (hU : RealizesUnion M N e K U) (hy : Trace N U (e a.thetaRank) Y) :
    ∀ α, N.mem α (e a.delta) → ∃ V, Trace N Y α V ∧
      N.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP n)) V (e a.omega) := by
  intro z hz
  obtain ⟨α, ha, rfl⟩ := (full _ _).mp hz
  obtain ⟨X, kx, localize⟩ := local_segment_on C data side gen cof α ha
  obtain ⟨W, cut⟩ := KP.intersection_exists_d (ZF.modelsKP Z) X α
  have tw : Trace M X α W := cut
  have hx := side.sound X (gen.proper X kx).1
  have size := hx.2.2.mono Z tw.left
  rw [kind] at size
  obtain ⟨f, fn⟩ := (show M.CardinalLessOrEqual I W a.omega from size)
  refine ⟨e W, ?_, e f, image_injection_l (hEN := n.1) (hPN := KP.exists_pair (ZF.modelsKP n))
    e inj full fn⟩
  intro t
  constructor
  · intro h
    obtain ⟨β, bw, rfl⟩ := (full W t).mp h
    obtain ⟨bx, ba⟩ := (tw β).mp bw
    have bd := data.regular.isCardinal.1.transitive _ ha β ba
    have bt := v_transitive_l I data.middleRank _ (delta_below C data) β bd
    exact ⟨(hy _).mpr ⟨(hU _).mpr ⟨_, ⟨X, kx, bx⟩, rfl⟩, (image_member_l e inj full).mpr bt⟩,
      (image_member_l e inj full).mpr ba⟩
  · rintro ⟨h, hm⟩
    obtain ⟨β, ba, rfl⟩ := (full α t).mp hm
    obtain ⟨b, bu, eq⟩ := (hU _).mp ((hy _).mp h).1
    have bx := (localize β ba).mp (inj eq ▸ bu)
    exact (image_member_l e inj full).mpr ((tw β).mpr ⟨bx, ba⟩)

theorem countable_segments (n : N.Models ZF) (data : a.Data I)
    (kind : a.kind = .countable) (side : Side a I P R)
    (gen : Generic_d M P R P K) (cof : Above a K)
    (hU : RealizesUnion M N e K U) (hy : Trace N U (e a.thetaRank) Y) :
    ∀ α, N.mem α (e a.delta) → ∃ V, Trace N Y α V ∧
      N.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP n)) V (e a.omega) :=
  countable_segments_on C inj full n data kind (side.facts C) gen cof hU hy

end Extension
end UltimateL.CoveringInternal
