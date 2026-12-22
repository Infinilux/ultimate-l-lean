import UltimateL_PrelimSyntax

/-! # The internal side-condition poset (Definitions 2.4–2.5)
Separate out all elementary conditions on the encoded structure. The
size tests, finite sets of named parameters, elementary submodels and
order graphs are internal. Membership in this poset implies the external
standard-formula side conditions; we do not reverse that implication in
nonstandard models.
-/

namespace UltimateL.Prelim

open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.Model.Forcing.Internal

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
  {ω δ A W X C R : M.Domain} {names : List M.Domain} {k : Kind}

theorem finite_names (zf : M.Models ZF) (hw : M.IsOmega ω) (params : List M.Domain) :
    ∃ N, Finite_d I ω N ∧ ∀ x, M.mem x N ↔ x ∈ params := by
  induction params with
  | nil =>
    obtain ⟨o, ho, _⟩ := hw.1.1
    exact ⟨o, ZF.finite_empty_l I zf hw ho, fun x =>
      iff_of_false (ho x) (List.not_mem_nil (a := x))⟩
  | cons a l ih =>
    obtain ⟨N, f, read⟩ := ih
    obtain ⟨N', ins⟩ := KP.exists_insert (ZF.modelsKP zf) N a
    refine ⟨N', ZF.finite_insert_l I zf hw f ins, fun x => ?_⟩
    rw [ins x, read x, List.mem_cons, or_comm]

/-- Condition predicate before collecting the set. -/
def InternalCond (k : Kind) (ω δ A W : M.Domain) (params : List M.Domain) (X : M.Domain) : Prop :=
  InternalElem I ω A W X ∧ (∀ x, x ∈ params → M.mem x X) ∧ Small I k ω δ X

theorem internal_carrier (zf : M.Models ZF) (hw : M.IsOmega ω)
    (k : Kind) (δ A W : M.Domain) (params : List M.Domain) :
    ∃ C, ∀ X, M.mem X C ↔ InternalCond I k ω δ A W params X := by
  obtain ⟨N, _, read⟩ := finite_names I zf hw params
  have param (X : M.Domain) : M.MemberSubset N X ↔ ∀ x, x ∈ params → M.mem x X :=
    ⟨fun h x hx => h x ((read x).mpr hx), fun h x hx => h x ((read x).mp hx)⟩
  have sub (X : M.Domain) (h : InternalElem I ω A W X) : M.MemberSubset X A := by
    obtain ⟨_, _, _, _, _, p, _⟩ := h
    exact p.subset
  cases k with
  | full =>
    obtainₛ C, hc := ⟪X ∈ 𝒫(A) | InternalElem(ω, A, W, X) ∧ N ⊆ X ∧
      Formula.satisfies_cardinalLess_iff(X, δ)⟫ using I
    refine ⟨C, fun X => (hc X).trans ?_⟩
    exact ⟨fun h => ⟨h.2.1, (param X).mp h.2.2.1, h.2.2.2⟩,
      fun h => ⟨sub X h.1, h.1, (param X).mpr h.2.1, h.2.2⟩⟩
  | countable =>
    obtainₛ C, hc := ⟪X ∈ 𝒫(A) | InternalElem(ω, A, W, X) ∧ N ⊆ X ∧
      Formula.satisfies_cardinalLessOrEqual_iff(X, ω)⟫ using I
    refine ⟨C, fun X => (hc X).trans ?_⟩
    exact ⟨fun h => ⟨h.2.1, (param X).mp h.2.2.1, h.2.2.2⟩,
      fun h => ⟨sub X h.1, h.1, (param X).mpr h.2.1, h.2.2⟩⟩

theorem seed_capacity (zf : M.Models ZF) (hw : M.IsOmega ω) (above : M.mem ω δ)
    (card : M.IsCardinal I δ) (size : Small I k ω δ X) :
    ∃ μ, M.IsInfiniteCardinal I ω μ ∧ M.CardinalLessOrEqual I X μ ∧
      ∀ Y, M.CardinalLessOrEqual I Y μ → Small I k ω δ Y := by
  cases k with
  | countable =>
    exact ⟨ω, ⟨ZF.omega_cardinal_l I zf hw,
      ZF.exists_inclusionInjection zf I (fun _ h => h)⟩, size, fun _ a => a⟩
  | full =>
    obtain ⟨α, ha, a, xa⟩ := ZF.ordinal_small_bound_l I zf card.1 size
    obtain ⟨μ, hm, inf, ⟨b, am⟩, _⟩ := ZF.common_cardinal_l I zf card.1 above ha above
    refine ⟨μ, inf, ZF.exists_compositionInjection zf I xa am, ?_⟩
    rintro Y ⟨f, yf⟩
    obtain ⟨g, mg⟩ := ZF.exists_inclusionInjection zf I (card.1.transitive μ hm)
    refine ⟨ZF.exists_compositionInjection zf I yf mg, fun eq => ?_⟩
    obtain ⟨r, hr⟩ := Structure.Equinumerous.symm zf I eq
    exact card.2 μ hm (ZF.equinumerous_of_cardinalLessOrEqual zf I ⟨g, mg⟩
      (ZF.exists_compositionInjection zf I hr.1 yf))

/-- The internal conditions are cofinal under *inclusion* above all
seeds of the permitted size. This does not claim end-extension density. -/
theorem internal_hull (z : M.Models ZFC) (hw : M.IsOmega ω) (above : M.mem ω δ)
    (card : M.IsCardinal I δ) (ne : ∃ x, M.mem x A) (wa : Sub M W A)
    (named : ∀ a, a ∈ names → M.mem a A)
    (sub : Sub M X A) (size : Small I k ω δ X) :
    ∃ Y, InternalCond I k ω δ A W names Y ∧ Sub M X Y := by
  let zf := ZFC.models_zf_l z
  obtain ⟨μ, inf, bound, ok⟩ := seed_capacity I zf hw above card size
  obtain ⟨N, fin, read⟩ := finite_names I zf hw names
  obtain ⟨f, count⟩ := ZF.finite_countable_l I zf hw fin
  obtain ⟨g, go⟩ := inf.2
  obtain ⟨B, un⟩ := KP.exists_unionOfTwo (ZF.modelsKP zf) X N
  have bnd := ZF.infinite_union_two_l I zf hw inf bound
    (ZF.exists_compositionInjection zf I count go) un
  have ba : M.MemberSubset B A :=
    fun x hx => ((un x).mp hx).elim (sub x) (fun h => named x ((read x).mp h))
  obtain ⟨c, R, pred⟩ := spred_exists_l I zf ne wa
  obtain ⟨Y, _, _, sy, by', yb, ey⟩ := selem_hull_bound_l I z hw inf pred.1 ba bnd
  exact ⟨Y, ⟨⟨c, R, _, _, pred, sy, ey⟩,
    fun x hx => by' x ((un x).mpr (Or.inr ((read x).mpr hx))), ok Y yb⟩,
      fun x hx => by' x ((un x).mpr (Or.inl hx))⟩

/-- All clauses are intrinsic to C and R: the membership test quantifies
over all formulas of M and the graph is the literal end-extension order. -/
structure SidePoset (k : Kind) (ω δ A W : M.Domain) (params : List M.Domain)
    (C R : M.Domain) : Prop where
  carrier : ∀ X, M.mem X C ↔ InternalCond I k ω δ A W params X
  graph : ∀ Y X, Entry_d M Y X R ↔ M.mem Y C ∧ M.mem X C ∧ EndExt M δ (V_d I) Y X
  order : Cond_order_d M C R C
  relation : M.IsSetRelationOn I R C
  inhabited : ∃ X, M.mem X C

theorem SidePoset.external (q : SidePoset I k ω δ A W names C R)
    (zf : M.Models ZF) (hw : M.IsOmega ω) (tr : M.TransitiveSet A)
    (hx : M.mem X C) : XCond I k ω δ (fun x y => Rd_entry_d x y W) A names X := by
  obtain ⟨el, hn, size⟩ := (q.carrier X).mp hx
  exact ⟨el.external I zf hw tr, hn, size⟩

theorem sidePoset_exists (z : M.Models ZFC) (hw : M.IsOmega ω) (above : M.mem ω δ)
    (card : M.IsCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l z))) δ)
    (ne : ∃ x, M.mem x A) (wa : Sub M W A) (k : Kind)
    (named : ∀ a, a ∈ names → M.mem a A) :
    ∃ C R, SidePoset (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l z))) k ω δ A W names C R := by
  let zf := ZFC.models_zf_l z
  let J := kp_pair_l (ZF.modelsKP zf)
  obtain ⟨C, mc⟩ := internal_carrier J zf hw k δ A W names
  obtain ⟨R, graph, order, rel⟩ := endExt_graph zf δ C
  obtain ⟨o, ho, _⟩ := hw.1.1
  have empty (B : M.Domain) : Sub M o B := fun x hx => (ho x hx).elim
  have size : Small J k ω δ o := by
    cases k with
    | countable => exact ZF.exists_inclusionInjection zf J (empty ω)
    | full =>
      refine ⟨ZF.exists_inclusionInjection zf J (empty δ), ?_⟩
      rintro ⟨f, hf⟩
      obtain ⟨x, hx, _⟩ := hf.2 ω above
      exact ho x hx
  obtain ⟨X, hx, _⟩ := internal_hull J z hw above card ne wa named (empty A) size
  exact ⟨C, R, mc, graph, order, rel, X, (mc X).mpr hx⟩

/-- Apply to any limit-rank level and any set relation on it, in
particular the chosen well-order. The source relation need not be a
member of the level. Both variants have an actual nonempty forcing. -/
theorem rank_poset_exists (z : M.Models ZFC) (hw : M.IsOmega ω) (above : M.mem ω δ)
    (card : M.IsCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l z))) δ)
    {θ : M.Domain} (lim : M.IsLimitOrdinal θ)
    (rank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l z))) θ A)
    (rel : M.IsSetRelationOn (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l z))) W A)
    (k : Kind) (named : ∀ a, a ∈ names → M.mem a A) :
    ∃ C R, SidePoset (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l z))) k ω δ A W names C R ∧
      ∀ X, M.mem X C → XCond (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l z)))
        k ω δ (fun x y => Rd_entry_d x y W) A names X := by
  let zf := ZFC.models_zf_l z
  let J := kp_pair_l (ZF.modelsKP zf)
  obtain ⟨α, ha⟩ := lim.2.1
  have ne : ∃ x, M.mem x A := ⟨α, ZF.v_ordinal_mem_l J zf rank ha⟩
  obtain ⟨C, R, q⟩ := sidePoset_exists z hw above card ne
    (relation_subset zf lim rank rel) k named
  exact ⟨C, R, q, fun _ => q.external J zf hw (v_transitive_l J rank)⟩

end UltimateL.Prelim
