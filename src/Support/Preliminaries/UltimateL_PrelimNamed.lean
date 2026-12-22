import UltimateL_PrelimStandard
import UltimateL_PrelimAlgebras
import UltimateL_PrelimCardinal

/-! # Actual side-condition forcings on both named rank segments
The restrictions of the order correspond to two different graphs.
Containment of all lower-level names and projection of the cutoff are
tracked independently of the internally computed graph representation.
-/
namespace UltimateL.Prelim
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
  (zf : M.Models ZF) {ω α β A W X T C R D : M.Domain}

include zf in
theorem add_omega_limit (hw : M.IsOmega ω) (ord : M.IsOrdinal α)
    (sum : M.IsOrdinalAddition I β α ω) : M.mem α β ∧ M.IsLimitOrdinal β := by
  obtain ⟨o, ho, ho'⟩ := hw.1.1
  have limit := hw.isLimitOrdinal (ZF.modelsKP zf)
  have into := (ZF.ordinalAddition_mem_iff zf I (value := α) limit.1 sum).mpr
    (.inr ⟨o, ho', (ZF.ordinalAddition_zero_iff zf I ho).mpr rfl⟩)
  refine ⟨into, ZF.ordinalAddition_isOrdinal zf I ord limit.1 sum, ⟨α, into⟩, ?_⟩
  obtain ⟨L, read, un⟩ := (ZF.ordinalAddition_limit_iff zf I limit).mp sum
  intro x hx
  obtain ⟨y, hy, xy⟩ := (un x).mp hx
  exact ⟨y, (ZF.ordinalAddition_mem_iff zf I limit.1 sum).mpr (.inr ((read y).mp hy)), xy⟩

variable {r s : M.Domain → M.Domain → Prop} {m : Nat}
def Agree (M : Structure.{u}) (A : M.Domain) (r s : M.Domain → M.Domain → Prop) : Prop :=
  ∀ x, M.mem x A → ∀ y, M.mem y A → (r x y ↔ s x y)

theorem sat_agree (agree : Agree M A r s) (φ : Form m) (v : Fin m → M.Domain)
    (hv : ∀ i, M.mem (v i) A) : Sat M r A φ v ↔ Sat M s A φ v := by
  induction φ with
  | eq | mem => simp only [Sat]
  | rel i j => exact (by rw [Sat, Sat]; exact agree _ (hv i) _ (hv j))
  | neg φ ih => rw [Sat, Sat, ih v hv]
  | conj φ ψ ih jh => rw [Sat, Sat, ih v hv, jh v hv]
  | ex φ ih =>
    rw [Sat, Sat]
    apply exists_congr
    intro x
    exact and_congr_right (fun hx => ih _ (push_mem hx hv))

theorem Elem.agree (e : Elem M r A X) (agree : Agree M A r s) : Elem M s A X := by
  have small : Agree M X r s := fun x hx y hy => agree x (e.1 _ hx) y (e.1 _ hy)
  exact ⟨e.1, fun φ v hv => (sat_agree small φ v hv).symm.trans
    ((e.2 φ v hv).trans (sat_agree agree φ v (fun i => e.1 _ (hv i))))⟩

include zf in
/-- Restrict a coded well-order to a smaller carrier. This trims any
irrelevant pairs outside the carrier as well. -/
theorem restrict_wellorder (wo : M.IsSetCodedWellOrder I R D)
    (sub : Sub M A D) :
    ∃ W, M.IsSetRelationOn I W A ∧ M.IsSetCodedWellOrder I W A ∧
      ∀ x y, M.PairMember I x y W ↔ M.mem x A ∧ M.mem y A ∧ M.PairMember I x y R := by
  obtainₛ W, rel, read := ⟪x, y ∈ A | Formula.satisfies_orderedPairMem_iff(x, y, R)⟫ using I
  refine ⟨W, rel, ⟨⟨rel.1, ⟨?_, ?_⟩, ?_⟩, ?_⟩, read⟩
  · exact fun x hx h => wo.linear.2.1.1 x (sub x hx) ((read x x).mp h).2.2
  · intro x hx y hy z hz xy yz
    exact (read x z).mpr ⟨hx, hz, wo.linear.2.1.2 x (sub x hx) y (sub y hy) z (sub z hz)
      ((read x y).mp xy).2.2 ((read y z).mp yz).2.2⟩
  · intro x hx y hy
    rcases wo.linear.2.2 x (sub x hx) y (sub y hy) with eq | xy | yx
    · exact .inl eq
    · exact .inr (.inl ((read x y).mpr ⟨hx, hy, xy⟩))
    · exact .inr (.inr ((read y x).mpr ⟨hy, hx, yx⟩))
  · intro B hb ne
    obtain ⟨x, hx, least⟩ := wo.least B (fun y hy => sub _ (hb _ hy)) ne
    exact ⟨x, hx, fun y hy => (least y hy).imp id
      (fun xy => (read x y).mpr ⟨hb x hx, hb y hy, xy⟩)⟩

/-- A side forcing with the named rank-level well-order realized by W. -/
structure NamedPoset (k : Kind) (ω δ θ A : M.Domain) (r : M.Domain → M.Domain → Prop)
    (names : List M.Domain) (W C R : M.Domain) : Prop extends
    SidePoset I k ω δ A W names C R where
  isOmega : M.IsOmega ω
  limit : M.IsLimitOrdinal θ
  rank : V_d I θ A
  coded : M.IsSetRelationOn I W A
  well : M.IsSetCodedWellOrder I W A
  agrees : Agree M A r (fun x y => Rd_entry_d x y W)

variable {k : Kind} {δ θ : M.Domain} {names : List M.Domain}

include zf in
theorem NamedPoset.sound {K : kpair_convention_l.Interpretation M}
    (p : NamedPoset K k ω δ θ A r names W C R) (hx : M.mem X C) :
    XCond K k ω δ r A names X := by
  obtain ⟨h, hs⟩ := p.toSidePoset.external K zf p.isOmega (v_transitive_l K p.rank) hx
  exact ⟨h.agree (fun x hx y hy => (p.agrees x hx y hy).symm), hs⟩

theorem NamedPoset.exact_iff
    (p : NamedPoset (kp_pair_l (ZF.modelsKP zf)) k ω δ θ A r names W C R)
    (std : OmegaStandard M ω) :
    M.mem X C ↔ XCond (kp_pair_l (ZF.modelsKP zf)) k ω δ r A names X := by
  refine ⟨p.sound zf, fun h => (p.carrier X).mpr ?_⟩
  apply (internalCond_iff _ zf p.isOmega std p.limit p.rank p.coded k δ names).mpr
  exact ⟨h.1.agree p.agrees, h.2⟩

variable (z : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l z
local notation "J" => kp_pair_l (ZF.modelsKP Z)

theorem named_poset_exists (k : Kind) (hw : M.IsOmega ω) (above : M.mem ω δ)
    (card : M.IsCardinal J δ) (lim : M.IsLimitOrdinal θ) (rank : V_d J θ A)
    (wo : M.IsSetCodedWellOrder J W D) (agree : Agree M D r (fun x y => Rd_entry_d x y W))
    (sub : Sub M A D) (named : ∀ a, a ∈ names → M.mem a A) :
    ∃ B C R, NamedPoset J k ω δ θ A r names B C R := by
  obtain ⟨B, rel, well, read⟩ := restrict_wellorder J Z wo sub
  obtain ⟨C, R, p, _⟩ := rank_poset_exists z hw above card lim rank rel k named
  refine ⟨B, C, R, p, hw, lim, rank, rel, well, fun x hx y hy => ?_⟩
  exact (agree x (sub x hx) y (sub y hy)).trans
    ⟨fun h => (read x y).mpr ⟨hx, hy, h⟩, fun h => ((read x y).mp h).2.2⟩

namespace Parameters
variable {a : Parameters M}

abbrev Lower (a : Parameters M) (W C R : M.Domain) : Prop :=
  NamedPoset I a.kind a.omega a.delta a.lowHeight a.low a.relation a.lowNames W C R

abbrev Upper (a : Parameters M) (W C R : M.Domain) : Prop :=
  NamedPoset I a.kind a.omega a.delta a.highHeight a.high a.relation a.highNames W C R

/-- The two named forcings of 2.3–2.5 are actually sets of the universe,
and their graphs are true end-extension graphs. -/
theorem Data.posets (h : a.Data J) :
    (∃ B C R, a.Lower J B C R) ∧ (∃ W D S, a.Upper J W D S) := by
  obtain ⟨W, wo, read⟩ := h.orderRestriction
  have hw := h.towerData.omega
  have card := h.regular.isCardinal
  have lo := (add_omega_limit J Z hw h.lamSuccSucc.1.1 h.lowSum).2
  have hi := (add_omega_limit J Z hw h.thetaRegular.isCardinal.1 h.highSum).2
  exact ⟨named_poset_exists z a.kind hw h.above card lo h.lowRank wo read
      (h.toRankData.low_sub Z) h.lowInside,
    named_poset_exists z a.kind hw h.above card hi h.highRank wo read
      (fun _ hx => hx) h.highInside⟩

end Parameters
end UltimateL.Prelim
