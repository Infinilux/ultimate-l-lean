import UltimateL_PrelimNamed
import YesMetaZFC.Model.Forcing.Ground.RankExtension
import YesMetaZFC.SetTheory.Card.OrdinalImage
import YesMetaZFC.SetTheory.Card.InfiniteBound

/-! # A uniform rank budget for forcing names
Below an uncountable initial ordinal κ, addition and multiplication
stay below κ. For α < κ use the limit level ω·(σ+α)+ω. Every earlier
budget is bounded by ω·(σ+α), independently of the size of V_α and the
cofinality of κ. Here σ is chosen with the forcing carrier in V_σ.
-/

namespace UltimateL.Prelim
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP Z)
variable {ω κ α β σ γ t : M.Domain}

theorem ordinal_below {μ : M.Domain} (card : M.IsCardinal I κ)
    (hm : M.mem μ κ) (ord : M.IsOrdinal t) (le : M.CardinalLessOrEqual I t μ) :
    M.mem t κ := by
  apply Classical.byContradiction
  intro no
  have sub : Sub M κ t := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) card.1 ord with eq | lt | gt
    · exact eq ▸ (fun _ h => h : Sub M κ κ)
    · exact ord.transitive κ lt
    · exact (no gt).elim
  obtain ⟨f, hf⟩ := ZF.exists_inclusionInjection Z I sub
  obtain ⟨g, hg⟩ := le
  exact card.2 μ hm (ZF.equinumerous_of_cardinalLessOrEqual Z I
    (ZF.exists_inclusionInjection Z I (card.1.transitive μ hm))
    (ZF.exists_compositionInjection Z I hf hg))

theorem sum_below (card : M.IsCardinal I κ) (hw : M.IsOmega ω) (above : M.mem ω κ)
    (ha : M.mem α κ) (hb : M.mem β κ) (sum : M.IsOrdinalAddition I t α β) :
    M.mem t κ := by
  let J := kp_pair_l (ZF.modelsKP Z)
  obtain ⟨μ, hm, inf, a, b⟩ := ZF.common_cardinal_l J Z card.1 above ha hb
  have ob := card.1.mem hb
  have ot := ZF.ordinalAddition_isOrdinal Z J (card.1.mem ha) ob sum
  obtainₛ T, ht := ⟪y ∈ t | ∃ i ∈ β, ordAdd(y, α, i)⟫ using J
  obtainₛ (point) f, fn, read := ⟪i ∈ β ↦ y ∈ T | ordAdd(y, α, i)⟫ using J
  case value =>
    intro i hi
    obtain ⟨y, h, un⟩ := ZF.ordinalAddition_existsUnique Z J α (ob.mem hi)
    exact ⟨y, (ht y).mpr ⟨(ZF.ordinalAddition_mem_iff Z J ob sum).mpr (.inr ⟨i, hi, h⟩),
      i, hi, h⟩, h, fun z hz => (un z hz).symm⟩
  have onto : M.IsSetSurjectiveOnto J f β T := by
    intro y hy
    obtain ⟨i, hi, add⟩ := ((ht y).mp hy).2
    exact ⟨i, hi, (read i y).mpr ⟨hi, add⟩⟩
  have tail := ZF.ordinal_image_bound_l J Z inf.1.1 b fn onto
  refine ordinal_below Z card hm ot (ZF.infinite_union_two_l J Z hw inf a tail ?_)
  intro y
  constructor
  · intro h
    rcases (ZF.ordinalAddition_mem_iff Z J ob sum).mp h with head | tail
    · exact .inl head
    · exact .inr ((ht y).mpr ⟨h, tail⟩)
  · exact fun h => h.elim (fun hy => (ZF.ordinalAddition_mem_iff Z J ob sum).mpr (.inl hy))
      (fun hy => ((ht y).mp hy).1)

theorem product_below (card : M.IsCardinal I κ) (hw : M.IsOmega ω) (above : M.mem ω κ)
    (ha : M.mem α κ) (hb : M.mem β κ) (mul : M.IsOrdinalMultiplication I t α β) :
    M.mem t κ := by
  let J := kp_pair_l (ZF.modelsKP Z)
  obtain ⟨μ, hm, inf, a, b⟩ := ZF.common_cardinal_l J Z card.1 above ha hb
  have oa := card.1.mem ha
  have ob := card.1.mem hb
  have ot := ZF.ordinalMultiplication_isOrdinal Z J oa ob mul
  obtain ⟨P, hp⟩ := ZF.exists_cartesianProduct Z J β α
  obtainₛ (point) f, fn, read := ⟪p ∈ P ↦ y ∈ t | ∃ i ∈ β, ∃ j ∈ α,
    KPair_d(p, i, j) ∧ ∃ u, ordMul(u, α, i) ∧ ordAdd(y, u, j)⟫ using J
  case value =>
    intro p ep
    obtain ⟨i, hi, j, hj, pair⟩ := (hp p).mp ep
    obtain ⟨u, hu, unique⟩ := ZF.ordinalMultiplication_existsUnique Z J α (ob.mem hi)
    obtain ⟨y, h, un⟩ := ZF.ordinalAddition_existsUnique Z J u (oa.mem hj)
    refine ⟨y, (ZF.ordinalMultiplication_mem_iff Z J oa ob mul).mpr ⟨i, hi, u, hu, j, hj, h⟩,
      ⟨i, hi, j, hj, pair, u, hu, h⟩, ?_⟩
    rintro z ⟨i', _, j', _, pair', u', hu', hz⟩
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M pair pair'
    have eq := unique u' hu'
    subst u'
    exact (un z hz).symm
  have onto : M.IsSetSurjectiveOnto J f P t := by
    intro y hy
    obtain ⟨i, hi, u, hu, j, hj, h⟩ := (ZF.ordinalMultiplication_mem_iff Z J oa ob mul).mp hy
    obtain ⟨p, pair⟩ := J.total i j
    have ep := (hp p).mpr ⟨i, hi, j, hj, pair⟩
    exact ⟨p, ep, (read p y).mpr ⟨ep, i, hi, j, hj, pair, u, hu, h⟩⟩
  exact ordinal_below Z card hm ot
    (ZF.ordinal_image_bound_l J Z inf.1.1 (ZF.infinite_product_l J Z hw inf b a hp) fn onto)

section
variable {𝒞 : OrderedPairConvention} (J : 𝒞.Interpretation M)
set_predicate BudgetAt / budgetFormula (ω σ α t) in M using J :=
  ⟪∃ ξ μ, ordAdd(ξ, σ, α) ∧ ordMul(μ, ω, ξ) ∧ ordAdd(t, μ, ω)⟫

end

theorem budget_unique (hw : M.IsOmega ω) (os : M.IsOrdinal σ) (oa : M.IsOrdinal α)
    {u : M.Domain} (a : BudgetAt I ω σ α t) (b : BudgetAt I ω σ α u) : t = u := by
  obtain ⟨ξ, μ, hξ, hμ, ht⟩ := a
  obtain ⟨ξ', μ', hξ', hμ', hu⟩ := b
  have oξ := ZF.ordinalAddition_isOrdinal Z I os oa hξ
  obtain ⟨_, _, eq⟩ := ZF.ordinalAddition_existsUnique Z I σ oa
  have e := (eq ξ' hξ').trans (eq ξ hξ).symm
  subst ξ'
  obtain ⟨_, _, eq'⟩ := ZF.ordinalMultiplication_existsUnique Z I ω oξ
  have e' := (eq' μ' hμ').trans (eq' μ hμ).symm
  subst μ'
  obtain ⟨_, _, endeq⟩ := ZF.ordinalAddition_existsUnique Z I μ (hw.isOrdinal (ZF.modelsKP Z))
  exact (endeq t ht).trans (endeq u hu).symm

theorem budget_graph (card : M.IsCardinal I κ) (hw : M.IsOmega ω)
    (above : M.mem ω κ) (hs : M.mem σ κ) :
    ∃ L, M.IsSetFunctionFromTo I L κ κ ∧
      ∀ α t, Entry_d M α t L ↔ M.mem α κ ∧ BudgetAt I ω σ α t := by
  let J := kp_pair_l (ZF.modelsKP Z)
  obtainₛ (point) L, fn, read := ⟪α ∈ κ ↦ t ∈ κ | BudgetAt(ω, σ, α, t)⟫ using J
  case value =>
    intro α ha
    obtain ⟨ξ, hξ, _⟩ := ZF.ordinalAddition_existsUnique Z I σ (card.1.mem ha)
    have xi := sum_below Z card hw above hs ha hξ
    obtain ⟨μ, hμ, _⟩ := ZF.ordinalMultiplication_existsUnique Z I ω (card.1.mem xi)
    have mu := product_below Z card hw above above xi hμ
    obtain ⟨t, ht, _⟩ := ZF.ordinalAddition_existsUnique Z I μ (card.1.mem above)
    have tk := sum_below Z card hw above mu above ht
    have b : BudgetAt I ω σ α t := ⟨ξ, μ, hξ, hμ, ht⟩
    exact ⟨t, tk, b, fun _ b' => budget_unique Z hw (card.1.mem hs) (card.1.mem ha) b b'⟩
  exact ⟨L, fn, read⟩

/-- A single bound below t for *all* earlier budgets, not merely for
the members of a small subset of α. -/
theorem budget_window (hw : M.IsOmega ω) (os : M.IsOrdinal σ) (oa : M.IsOrdinal α)
    (b : BudgetAt I ω σ α t) :
    M.IsLimitOrdinal t ∧ M.mem σ t ∧ ∃ μ, M.mem μ t ∧
      ∀ β v, M.mem β α → BudgetAt I ω σ β v → Sub M v μ := by
  obtain ⟨ξ, μ, hξ, hμ, ht⟩ := b
  have ow := hw.isOrdinal (ZF.modelsKP Z)
  have ox := ZF.ordinalAddition_isOrdinal Z I os oa hξ
  have om := ZF.ordinalMultiplication_isOrdinal Z I ow ox hμ
  obtain ⟨mt, limit⟩ := add_omega_limit I Z hw om ht
  have xt : M.mem ξ t := by
    rcases ZF.ordinalMultiplication_right_eq_or_mem Z I ow
        (hw.isLimitOrdinal (ZF.modelsKP Z)).2.1 ox hμ with eq | lt
    · exact eq.symm ▸ mt
    · exact limit.1.transitive μ mt ξ lt
  have st : M.mem σ t := by
    rcases ZF.ordinalAddition_left_eq_or_mem Z I oa hξ with eq | lt
    · exact eq.symm ▸ xt
    · exact limit.1.transitive ξ xt σ lt
  refine ⟨limit, st, μ, mt, ?_⟩
  rintro β v ba ⟨η, ν, hη, hν, hv⟩ y hy
  have oh := ZF.ordinalAddition_isOrdinal Z I os (oa.mem ba) hη
  have hlt := (ZF.ordinalAddition_values_mem_iff Z I os (oa.mem ba) oa hη hξ).mpr ba
  apply (ZF.ordinalMultiplication_mem_iff Z I ow ox hμ).mpr
  rcases (ZF.ordinalAddition_mem_iff Z I ow hv).mp hy with old | ⟨j, hj, add⟩
  · obtain ⟨i, hi, rest⟩ := (ZF.ordinalMultiplication_mem_iff Z I ow oh hν).mp old
    exact ⟨i, ox.transitive η hlt i hi, rest⟩
  · exact ⟨η, hlt, ν, hν, j, hj, add⟩

end UltimateL.Prelim
