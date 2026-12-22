import UltimateL_CoveringInternal
import UltimateL_PrelimForcing
import YesMetaZFC.Model.Forcing.Truth.Definability

/-!
# Internal dense sets, generic coverage, and Corollary 2.13

K is an external generic over the model M, not assumed to be a set in it.
Apply its density clause only to internally separated sets D_x. No
simultaneous external choice of witnesses or membership of ⋃K in M
is required. Instead of taking a non-strict supremum, choose a strict
upper bound for the ordinals covered by s inside the small model.
-/

namespace UltimateL.CoveringInternal

open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Prelim
open UltimateL.CaptureModel

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M}
  {X A S δ ω s x : M.Domain} {r : M.Domain → M.Domain → Prop}

/-- Strictly bound s ∩ δ by an old ordinal d. Formula variables: d, s, δ. -/
def boundFormula : Form 3 :=
  .conj (.mem 0 2) (.neg (.ex (.conj (.mem 0 2) (.conj (.mem 0 3) (.neg (.mem 0 1))))))

theorem bound_in_model (Z : M.Models ZF) (elem : Elem M r A X)
    (tr : M.TransitiveSet A) (reg : M.IsRegularCardinal I δ)
    (lim : M.IsLimitOrdinal δ) (above : M.mem ω δ)
    (dx : M.mem δ X) (sx : M.mem s X) (small : M.CardinalLess I s δ) :
    ∃ d, M.mem d X ∧ M.mem d δ ∧ ∀ β, M.mem β s → M.mem β δ → M.mem β d := by
  obtain ⟨J, cut⟩ := KP.intersection_exists_d (ZF.modelsKP Z) s δ
  have trace : Trace M s δ J := cut
  have size : Small I .full ω δ s := small
  obtain ⟨μ, hm, jm⟩ := (size.mono Z trace.left).has_bound Z lim.1 above
  obtain ⟨b, hb, upper⟩ := (ZF.small_subset_bounded_l I Z reg trace.right hm jm).exists_bound
  obtain ⟨t, ht, bt⟩ := lim.2.2 b hb
  let a : Fin 2 → M.Domain := Prelim.push s (fun _ => δ)
  have ha : ∀ i, M.mem (a i) X := push_mem sx (fun _ => dx)
  have da := elem.1 δ dx
  have read (d : M.Domain) :
      Sat M r A boundFormula (Prelim.push d a) ↔ M.mem d δ ∧
      ¬ ∃ β, M.mem β A ∧ M.mem β s ∧ M.mem β δ ∧ ¬ M.mem β d := by
    simp only [boundFormula, Sat]
    rfl
  have witness : Sat M r A boundFormula (Prelim.push t a) := by
    refine (read t).mpr ⟨ht, ?_⟩
    rintro ⟨β, _, bs, bd, miss⟩
    rcases upper β ((trace β).mpr ⟨bs, bd⟩) with h | h
    · exact miss (h.symm ▸ bt)
    · exact miss ((lim.1.mem ht).transitive b bt β h)
  obtain ⟨d, hd, spec⟩ := (tarskiVaught M r A X elem.1).mp elem boundFormula a ha
    ⟨t, tr δ da t ht, witness⟩
  obtain ⟨dd, bound⟩ := (read d).mp spec
  exact ⟨d, hd, dd, fun β bs bd => Classical.byContradiction fun miss =>
    bound ⟨β, tr δ da β bd, bs, bd, miss⟩⟩

/-- A genuine set of conditions in M, with no occurrence of XCond in
the separating formula. -/
theorem covers_set (Z : M.Models ZF) (P S x : M.Domain) :
    ∃ E, ∀ H, M.mem H E ↔ M.mem H P ∧ Covers M S x H := by
  obtainₛ E, read := ⟪H ∈ P | ∃ s ∈ H, s ∈ S ∧ x ∈ s⟫
  exact ⟨E, read⟩

/-- External union, interpreted on set codes from the ground structure. -/
def unionK (M : Structure.{u}) (K : M.Domain → Prop) (i : M.Domain) : Prop :=
  ∃ X, K X ∧ M.mem i X

variable (C : M.Models ZFC) {a : Parameters M} {D T G P R : M.Domain}
  {K : M.Domain → Prop}
local notation "Z" => ZFC.models_zf_l C
local notation "J" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))

/-- Assumptions identifying the two set codes for the side forcing.
The order code itself can be built using Prelim.endExt_graph. -/
structure Side (a : Parameters M) (I : 𝒞.Interpretation M) (P R : M.Domain) : Prop where
  carrier : ∀ X, M.mem X P ↔ a.HighCond I X
  order : ∀ H X, Entry_d M H X R ↔
    M.mem H P ∧ M.mem X P ∧ EndExt M a.delta (V_d I) H X

theorem side_exists (P : M.Domain) (car : ∀ X, M.mem X P ↔ a.HighCond J X) :
    ∃ R, Side a J P R ∧ Cond_order_d M P R P := by
  obtain ⟨R, h, ord, _⟩ := endExt_graph Z a.delta P
  exact ⟨R, ⟨car, h⟩, ord⟩

theorem dense_open_internal (data : a.Data J)
    (strong : M.IsStrongLimitCardinal J a.delta)
    (sk : SkolemGraph J a.omega a.high D T G a.relation)
    (codes : ∀ X, a.HighCond J X →
      GraphCodes J a.omega a.high a.smallPower X a.delta T G a.relation)
    (side : Side a J P R) (xθ : M.mem x a.thetaRank) :
    ∃ E, (∀ H, M.mem H E ↔ M.mem H P ∧ Covers M a.smallPower x H) ∧
      Lower_d M P R P (fun H => M.mem H E) ∧
      ∀ p, Dense_d M P R P (fun H => M.mem H E) p := by
  obtain ⟨E, read⟩ := covers_set Z P a.smallPower x
  refine ⟨E, read, ?_, ?_⟩
  · intro p q _ h hp
    exact (read q).mpr ⟨h.1, covers_open ((side.order q p).mp h.2.2).2.2 ((read p).mp hp).2⟩
  · intro _ q hq
    obtain ⟨H, hH, ext, cov⟩ := lemma_2_12 C data strong sk codes xθ ((side.carrier q).mp hq.1)
    have hp := (side.carrier H).mpr hH
    have hn : H ≠ P := fun h => KP.mem_irrefl_d (ZF.modelsKP Z) P (h ▸ hp)
    exact ⟨H, ⟨hp, hn, (side.order H q).mpr ⟨hp, hq.1, ext⟩⟩, (read H).mpr ⟨hp, cov⟩⟩

theorem generic_covers (data : a.Data J)
    (strong : M.IsStrongLimitCardinal J a.delta)
    (sk : SkolemGraph J a.omega a.high D T G a.relation)
    (codes : ∀ X, a.HighCond J X →
      GraphCodes J a.omega a.high a.smallPower X a.delta T G a.relation)
    (side : Side a J P R) (gen : Generic_d M P R P K) (xθ : M.mem x a.thetaRank) :
    ∃ s, unionK M K s ∧ M.mem s a.smallPower ∧ M.mem x s := by
  obtain ⟨E, read, _, dense⟩ := dense_open_internal C data strong sk codes side xθ
  obtain ⟨p, hp⟩ := gen.inhabited
  obtain ⟨q, hq, qe⟩ := gen.meets p hp E (dense p)
  obtain ⟨s, sq, sp, xs⟩ := ((read q).mp qe).2
  exact ⟨s, ⟨q, hq, sq⟩, sp, xs⟩

/-- Simultaneous cofinality for the two traces. The bound d lies in
the generic union and in V_Θ. -/
theorem corollary_2_13 (data : a.Data J)
    (strong : M.IsStrongLimitCardinal J a.delta)
    (sk : SkolemGraph J a.omega a.high D T G a.relation)
    (codes : ∀ X, a.HighCond J X →
      GraphCodes J a.omega a.high a.smallPower X a.delta T G a.relation)
    (side : Side a J P R) (gen : Generic_d M P R P K) :
    ∀ α, M.mem α a.delta →
      ∃ d, unionK M K d ∧ M.mem d a.thetaRank ∧ M.mem d a.delta ∧ M.mem α d := by
  have below := data.thetaRegular.isCardinal.1.transitive
    a.lowHeight data.thetaAbove a.delta (data.toRankData.delta_low Z)
  have sub : Sub M a.delta a.thetaRank := fun i h =>
    ZF.v_ordinal_mem_l J Z data.middleRank (data.thetaRegular.isCardinal.1.transitive _ below i h)
  intro α ha
  obtain ⟨s, ⟨X, kx, sx⟩, sp, hs⟩ := generic_covers C data strong sk codes side gen (sub α ha)
  have hx := (side.carrier X).mp (gen.proper X kx).1
  obtain ⟨d, dx, dd, upper⟩ := bound_in_model Z hx.1 (v_transitive_l J data.highRank)
    data.regular data.towerData.limit data.above
    (hx.2.1 a.delta (by simp [Parameters.highNames])) sx ((data.measureData.space s).mp sp).2
  exact ⟨d, ⟨X, kx, dx⟩, sub d dd, dd, upper α hs ha⟩

end UltimateL.CoveringInternal
