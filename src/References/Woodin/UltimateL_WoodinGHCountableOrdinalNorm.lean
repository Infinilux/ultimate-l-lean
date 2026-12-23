import YesMetaZFC.SetTheory.Pmax.Condition.OrderCountable
import UltimateL_WoodinGHNamedFormula
import UltimateL_WoodinGHFullRealCollapse

/-! The norm obtained by reading countable ordinal codes, with malformed
codes assigned zero. Everything here is internal, including countability. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R θ z f g κ : M.Domain}
set_predicate GhOrdName / ghOrdName_m (w z f g b i) in M using Z.1 :=
  ⟪Formula.satisfies_isOrdinal_iff(i) ∧ ∃ D T F, Kc_iso_d(w,z,f,g,b,D,T,F,i)⟫

set_predicate GhOrdRank / ghOrdRank_m (w z f g b i) in M using Z.1 :=
  ⟪GhOrdName(w,z,f,g,b,i) ∨ (Formula.satisfies_extensionalEq_iff_eq(i,z) ∧ ¬ ∃ j, GhOrdName(w,z,f,g,b,j))⟫

private theorem gh_code_ord_unique (real : Baire_d J w R) (hz : ∀ t, ¬ M.mem t z)
    (zw : M.mem z w) (idx : Kc_index_d J w f g) {x a b}
    (p : GhOrdName (M := M) w z f g x a) (q : GhOrdName (M := M) w z f g x b) : a = b := by
  obtain ⟨_,D,T,F,u⟩ := p
  obtain ⟨_,E,S,G,v⟩ := q
  have incl r (rf : Fn0_d w w r) : M.mem r R := (real.2 r).mpr (fn0_function_l K rf)
  exact (kc_eq_truth_l (A := R) Z real.1 idx hz zw incl u v).mp
    ((kc_eq_truth_l (A := R) Z real.1 idx hz zw incl u u).mpr rfl)

private theorem gh_ord_name_small (hart : M.IsHartogsNumber J κ w)
    {b i : M.Domain} (nm : GhOrdName (M := M) w z f g b i) : M.mem i κ := by
  obtain ⟨oi,_,T,_,iso⟩ := nm
  obtain ⟨h,tr,it,fn,inj⟩ := iso.cover_kp_l K
  have f := fn0_function_l K fn
  exact (hart.2 i oi).mpr (co_injection_restrict_l K (tr i it)
    ⟨f,fun a b n ha hb => inj a (f.input_mem_of_pairMember ha) b
      (f.input_mem_of_pairMember hb) n (f.output_mem_of_pairMember ha) ha hb⟩)

set_option maxHeartbeats 1800000 in
theorem gh_countable_ordinal_norm (real : Baire_d J w R) (hz : ∀ t, ¬ M.mem t z)
    (zw : M.mem z w) (idx : Kc_index_d J w f g) (hart : M.IsHartogsNumber J κ w) :
    ∃ F, M.IsSetFunctionFromTo J F R κ ∧ (∀ i, M.mem i κ → ∃ x, M.mem x R ∧ Rd_entry_d x i F) ∧
      ∀ x i, Rd_entry_d x i F ↔ M.mem x R ∧ GhOrdRank (M := M) w z f g x i := by
  let zn : M.IsOrdinal z := (real.1.isOrdinal K).mem zw
  obtain ⟨id,inj,_⟩ := ZF.exists_identityBijection Z J w
  have zk : M.mem z κ := (hart.2 z zn).mpr (co_injection_restrict_l K
    ((real.1.isOrdinal K).transitive.memberSubset zw) inj)
  have bdd x i (r : GhOrdRank (M := M) w z f g x i) : M.mem i κ := by
    rcases r with n | ⟨e,_⟩
    · exact gh_ord_name_small Z hart n
    · exact e.symm ▸ zk
  have un x i j (p : GhOrdRank (M := M) w z f g x i) (q : GhOrdRank (M := M) w z f g x j) : i = j := by
    rcases p with p | ⟨e,np⟩ <;> rcases q with q | ⟨e',nq⟩
    · exact gh_code_ord_unique Z real hz zw idx p q
    · exact (nq ⟨i,p⟩).elim
    · exact (np ⟨j,q⟩).elim
    · exact e.trans e'.symm
  obtainₛ (point) F,fn,read := ⟪x ∈ R ↦ i ∈ κ | GhOrdRank(w,z,f,g,x,i)⟫ using J
  case total =>
    intro x _
    by_cases h : ∃ i, GhOrdName (M := M) w z f g x i
    · obtain ⟨i,p⟩ := h
      exact ⟨i,Or.inl p⟩
    · exact ⟨z,Or.inr ⟨rfl,h⟩⟩
  refine ⟨F,fn,?_,read⟩
  intro i ik
  have oi := hart.1.mem ik
  obtain ⟨T,h,small⟩ := gh_counted_subset Z real.1 oi.transitive ((hart.2 i oi).mp ik)
    (show M.MemberSubset i i from fun _ p => p)
  obtain ⟨b,D,F',bin,nm⟩ := kc_object_encode_l Z real.1 zw idx small
  have br := (real.2 b).mpr (fn0_function_l K bin.1)
  exact ⟨b,br,(read b i).mpr ⟨br,Or.inl ⟨oi,D,T,F',nm⟩⟩⟩

#print axioms gh_countable_ordinal_norm
end UltimateL.Intro.RankMarker
