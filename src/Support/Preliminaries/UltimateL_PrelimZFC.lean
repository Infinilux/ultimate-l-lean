import UltimateL_PrelimElem
import YesMetaZFC.SetTheory.Card.SmallBound
import YesMetaZFC.SetTheory.Card.PowerBound
import YesMetaZFC.SetTheory.Card.Properties.Basic
import YesMetaZFC.SetTheory.Stationary.CountableTower

/-!
# Poveda 2.3–2.5: realization in a YesMetaZFC structure

The rank levels, injections and tower carriers in this file are *internal*
sets in the given structure. The quantification over formulas in `Elem`
is still external. Thus `XCond` is a predicate on sets, not yet a proof
that separation produces a single internal set coding the forcing X*.
-/

namespace UltimateL.Prelim

open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Stationary
open YesMetaZFC.Model.Forcing.Internal

universe u

variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- Definition 2.4: size bounds use set-coded injections in M. -/
def Small (k : Kind) (ω δ X : M.Domain) : Prop :=
  match k with
  | .full => M.CardinalLess I X δ
  | .countable => M.CardinalLessOrEqual I X ω

/-- X is elementary in (A, ∈, r, names), with the correct tower-dependent size. -/
def XCond (k : Kind) (ω δ : M.Domain) (r : M.Domain → M.Domain → Prop)
    (A : M.Domain) (names : List M.Domain) (X : M.Domain) : Prop :=
  Elem M r A X ∧ (∀ x, x ∈ names → M.mem x X) ∧ Small I k ω δ X

/-- Full and countable towers have different carriers, even at the same rank. -/
def Carrier (k : Kind) (ω V P : M.Domain) : Prop :=
  match k with
  | .full => Ft_carrier_d I ω V P
  | .countable => Ct_carrier_d I ω V P

/-- A tower at an actual rank V_δ, with the ground model's order graph. -/
structure Tower (k : Kind) (ω δ V P R : M.Domain) : Prop where
  omega : M.IsOmega ω
  limit : M.IsLimitOrdinal δ
  rank : V_d I δ V
  carrier : Carrier I k ω V P
  graph : ∀ a b, Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ TowerBelow M a b
  order : Cond_order_d M P R P
  nonempty : ∃ a, M.mem a P

variable {I} {k : Kind} {ω δ X Y Z d V D T U P R p q A B : M.Domain}
  {r : M.Domain → M.Domain → Prop} {names smaller : List M.Domain}

/-- The trace relation above is definitionally the upstream strengthening. -/
theorem towerBelow_iff : TowerBelow M q p ↔ Ft_le_d (M := M) q p := Iff.rfl

/-- Neither the existence of the carrier nor that of its order graph is
assumed. The canonical ordered-pair convention is Kuratowski. -/
theorem tower_exists (z : M.Models ZFC) (k : Kind)
    (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal δ)
    (rank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l z))) δ V) :
    ∃ P R, Tower (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l z))) k ω δ V P R := by
  cases k with
  | full =>
    obtain ⟨P, R, car, graph, ord, ne⟩ := ft_rank_exists_l (ZFC.models_zf_l z) hw lim rank
    exact ⟨P, R, hw, lim, rank, car, graph, ord, ne⟩
  | countable =>
    obtain ⟨P, R, car, graph, ord, ne⟩ := ct_rank_exists_l z hw lim rank
    exact ⟨P, R, hw, lim, rank, car, graph, ord, ne⟩

theorem Carrier.refines (h : Carrier I k ω V P) : Ft_refines_d I ω V P := by
  cases k with
  | full => exact Ft_carrier_d.refines_l I h
  | countable => exact Ct_carrier_d.refines_l I h

theorem Tower.capture_of_entry (h : Tower I k ω δ V P R) (he : Extensional M)
    (hq : Captures M X q) (le : Entry_d M q p R) : Captures M X p :=
  hq.weaken ((h.graph q p).mp le).2.2 he

theorem Tower.support_exists (h : Tower I k ω δ V P R) (hp : M.mem p P) :
    ∃ D, Support M p D ∧ ∀ x, M.mem x D → M.mem x V := by
  obtain ⟨pv, D, _, union, _⟩ := h.carrier.refines.valid p hp
  refine ⟨D, union, ?_⟩
  intro x hx
  obtain ⟨t, ht, hxt⟩ := (union x).mp hx
  have tr := v_transitive_l I h.rank
  exact tr t (tr p pv t ht) x hxt

/-- The required intersection and its union exist already under KP. -/
theorem cut_exists (h : M.Models KP) (δ X : M.Domain) : ∃ d, IsCut M δ X d := by
  obtain ⟨T, ht⟩ := KP.intersection_exists_d h X δ
  obtain ⟨d, hd⟩ := KP.exists_union h T
  exact ⟨d, IsCut.of_trace ht hd⟩

theorem IsCut.sub (h : IsCut M δ X d) (ord : M.IsOrdinal δ) : Sub M d δ := by
  intro α ha
  obtain ⟨β, _, hb, hab⟩ := (h α).mp ha
  exact ord.transitive β hb α hab

theorem IsCut.ordinal (h : IsCut M δ X d) (ord : M.IsOrdinal δ) : M.IsOrdinal d := by
  refine ord.of_transitive_subset (h.sub ord) ?_
  intro α ha γ hg
  obtain ⟨β, hx, hb, hab⟩ := (h α).mp ha
  exact (h γ).mpr ⟨β, hx, hb, (ord.mem hb).transitive α hab γ hg⟩

/-- A direct consequence of the upstream recursion for V, valid also if
X ∩ δ has a largest element or is empty. -/
theorem IsCut.low_iff (h : IsCut M δ X d) (zf : M.Models ZF)
    (ord : M.IsOrdinal δ) (vd : V_d I d D) (x : M.Domain) :
    Low M δ (V_d I) X x ↔ M.mem x D := by
  constructor
  · rintro ⟨β, hx, hb, U, vu, hu⟩
    obtain ⟨γ, W, hγ, vw, sub⟩ := (ZF.v_unfold_l I zf vu x).mp hu
    exact (ZF.v_unfold_l I zf vd x).mpr ⟨γ, W, (h γ).mpr ⟨β, hx, hb, hγ⟩, vw, sub⟩
  · intro hd
    obtain ⟨γ, W, hγ, vw, sub⟩ := (ZF.v_unfold_l I zf vd x).mp hd
    obtain ⟨β, hx, hb, hγβ⟩ := (h γ).mp hγ
    obtain ⟨U, vu⟩ := ZF.v_exists_l I zf (ord.mem hb)
    exact ⟨β, hx, hb, U, vu, (ZF.v_unfold_l I zf vu x).mpr ⟨γ, W, hγβ, vw, sub⟩⟩

/-- The paper's literal order: equality of actual internal intersections,
rather than an extra supplied cutoff or a surrogate height. -/
theorem endExt_iff_trace_eq (zf : M.Models ZF) (ord : M.IsOrdinal δ)
    (cut : IsCut M δ X d) (vd : V_d I d D) (tx : Trace M X D T) (ty : Trace M Y D U) :
    EndExt M δ (V_d I) Y X ↔ M.MemberSubset X Y ∧ T = U := by
  constructor
  · intro h
    refine ⟨h.1, zf.1.eq_of_same_members T U (fun x => (tx x).trans (Iff.trans ?_ (ty x).symm))⟩
    exact ⟨fun hx => ⟨h.1 x hx.1, hx.2⟩,
      fun hx => ⟨h.2 x ((cut.low_iff zf ord vd x).mpr hx.2) hx.1, hx.2⟩⟩
  · rintro ⟨sub, rfl⟩
    exact ⟨sub, fun x low hy => tx.left x ((ty x).mpr ⟨hy, (cut.low_iff zf ord vd x).mp low⟩)⟩

theorem Small.mono (h : Small I k ω δ X) (zf : M.Models ZF) (sub : Sub M Y X) :
    Small I k ω δ Y := by
  obtain ⟨f, hf⟩ := ZF.exists_inclusionInjection zf I sub
  cases k with
  | full =>
    change M.CardinalLess I X δ at h
    obtain ⟨g, hg⟩ := h.1
    refine ⟨ZF.exists_compositionInjection zf I hf hg, ?_⟩
    intro eq
    obtain ⟨u, hu⟩ := Structure.Equinumerous.symm zf I eq
    exact h.2 (ZF.equinumerous_of_cardinalLessOrEqual zf I h.1
      (ZF.exists_compositionInjection zf I hu.1 hf))
  | countable =>
    obtain ⟨g, hg⟩ := h
    exact ZF.exists_compositionInjection zf I hf hg

theorem Small.has_bound (h : Small I k ω δ X) (zf : M.Models ZF)
    (ord : M.IsOrdinal δ) (above : M.mem ω δ) :
    ∃ μ, M.mem μ δ ∧ M.CardinalLessOrEqual I X μ := by
  cases k with
  | full => exact ZF.ordinal_small_bound_l I zf ord h
  | countable => exact ⟨ω, above, h⟩

/-- The cutoff really lies below δ in *both* cases when δ is regular
and ω < δ. No external cofinality or countability assumption is used. -/
theorem Small.cut_mem (h : Small I k ω δ X) (zf : M.Models ZF)
    (reg : M.IsRegularCardinal I δ) (above : M.mem ω δ) (cut : IsCut M δ X d) :
    M.mem d δ := by
  have ord := reg.isCardinal.1
  obtain ⟨T, ht⟩ := KP.intersection_exists_d (ZF.modelsKP zf) X δ
  have tx : Trace M X δ T := ht
  obtain ⟨μ, hm, size⟩ := (h.mono zf tx.left).has_bound zf ord above
  obtain ⟨b, hb, bound⟩ := (ZF.small_subset_bounded_l I zf reg tx.right hm size).exists_bound
  refine KP.ordinal_mem_transitive_of_subset_l (ZF.modelsKP zf)
    (cut.ordinal ord) (ord.mem hb) ?_ ord.transitive hb
  intro α ha
  obtain ⟨β, hx, hd, hab⟩ := (cut α).mp ha
  rcases bound β ((tx β).mpr ⟨hx, hd⟩) with hβ | hβ
  · exact hβ ▸ hab
  · exact (ord.mem hb).transitive β hβ α hab

/-- Restrict an elementary condition to a named smaller carrier. All
constants of the smaller algebra must be named upstairs and live downstairs. -/
theorem XCond.project (h : XCond I k ω δ r A names X) (zf : M.Models ZF)
    (sub : Sub M D A) (hd : M.mem D X)
    (named : ∀ x, x ∈ smaller → x ∈ names) (inside : ∀ x, x ∈ smaller → M.mem x D)
    (tr : Trace M X D T) : XCond I k ω δ r D smaller T := by
  refine ⟨h.1.trace sub hd tr, ?_, h.2.2.mono zf tr.left⟩
  intro x hx
  exact (tr x).mpr ⟨h.2.1 x (named x hx), inside x hx⟩

/-- The small condition and its actual intersection witness exist. -/
theorem XCond.project_exists (h : XCond I k ω δ r A names X) (zf : M.Models ZF)
    (sub : Sub M D A) (hd : M.mem D X)
    (named : ∀ x, x ∈ smaller → x ∈ names) (inside : ∀ x, x ∈ smaller → M.mem x D) :
    ∃ T, Trace M X D T ∧ XCond I k ω δ r D smaller T := by
  obtain ⟨T, ht⟩ := KP.intersection_exists_d (ZF.modelsKP zf) X D
  exact ⟨T, ht, h.project zf sub hd named inside ht⟩

end UltimateL.Prelim
