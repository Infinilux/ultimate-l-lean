import YesMetaZFC.Model.Forcing.Stage.AntichainChoice

/-!
# From model maximal antichains to the internal generic-filter predicate

YesMetaZFC's `Generic_d` asks for all *locally* dense sets in the model,
not just maximal antichains. The enlargement by incompatibles and the
antichain used below are sets of that model. No generic is constructed
by enumerating its dense sets.
-/

namespace UltimateL.GenericCriterion

open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal

universe u
variable {M : Structure.{u}} {P R zero : M.Domain}

def Maximal (M : Structure.{u}) (P R zero A : M.Domain) : Prop :=
  Antichain_d M P R zero A ∧
  ∀ q, M.mem q P → q ≠ zero → ∃ a, M.mem a A ∧ Cmp_d M P R zero q a

theorem maximal_in_dense (hZFC : M.Models ZFC) (O : Cond_order_d M P R zero)
    {E : M.Domain}
    (dense : ∀ q, M.mem q P → q ≠ zero → ∃ t, Below_d M P R zero t q ∧ M.mem t E) :
    ∃ A, Maximal M P R zero A ∧ M.MemberSubset A E := by
  obtain ⟨A, sub, anti, inside⟩ := antichain_subset_l hZFC O E
  refine ⟨A, ⟨anti, ?_⟩, sub⟩
  intro q hq hn
  obtain ⟨t, ht, te⟩ := dense q hq hn
  obtain ⟨a, ha, s, hs, sa⟩ := inside t te ht.1 ht.2.1
  exact ⟨a, ha, s, below_trans_l O hq hs ht, sa⟩

theorem generic_of_maximal (hZFC : M.Models ZFC) (O : Cond_order_d M P R zero)
    {G : M.Domain → Prop}
    (proper : ∀ p, G p → M.mem p P ∧ p ≠ zero)
    (ne : ∃ p, G p)
    (up : ∀ p q, G p → M.mem q P → Entry_d M p q R → G q)
    (dir : ∀ p q, G p → G q → ∃ r, G r ∧ Entry_d M r p R ∧ Entry_d M r q R)
    (hits : ∀ A, Maximal M P R zero A → ∃ a, M.mem a A ∧ G a) :
    Generic_d M P R zero G := by
  refine ⟨proper, ne, up, dir, ?_⟩
  intro p gp D hd
  have hZF := ZFC.models_zf_l hZFC
  obtainₛ E, spec := ⟪q ∈ P | q ∈ D ∨ ¬ Cmp_d(P, R, zero, q, p)⟫
  have dense : ∀ q, M.mem q P → q ≠ zero → ∃ t, Below_d M P R zero t q ∧ M.mem t E := by
    intro q hq hn
    by_cases compat : Cmp_d M P R zero q p
    · obtain ⟨r, hr, rp⟩ := compat
      obtain ⟨s, hs, sd⟩ := hd r ⟨hr.1, hr.2.1, rp⟩
      exact ⟨s, below_trans_l O hq hs hr, (spec s).mpr ⟨hs.1, Or.inl sd⟩⟩
    · exact ⟨q, below_refl_l O hq hn, (spec q).mpr ⟨hq, Or.inr compat⟩⟩
  obtain ⟨A, hA, sub⟩ := maximal_in_dense hZFC O dense
  obtain ⟨a, ha, ga⟩ := hits A hA
  obtain ⟨b, gb, ba, bp⟩ := dir a p ga gp
  have hb := proper b gb
  exact ⟨a, ga, ((spec a).mp (sub a ha)).2.resolve_right
    (fun h => h ⟨b, ⟨hb.1, hb.2, ba⟩, bp⟩)⟩

end UltimateL.GenericCriterion
