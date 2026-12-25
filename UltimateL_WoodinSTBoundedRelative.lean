import UltimateL_WoodinSTDeltaParameters

/-! For the true x, S and every real y, y∈L[S,x] is equivalent
to one fixed bounded test over H.  The seed is recovered by minimality,
not supplied as an auxiliary parameter varying with x. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


set_predicate GhSTInsideSeed / ghSTInsideSeed_m (H S x T) in M using Z.1 :=
  ⟪T ∈ H ∧ ∃ p ∈ H, pair0_sat_l(p,S,x) ∧ Formula.satisfies_isTransitive_iff(T) ∧
   p ∈ T ∧ ∀ Q ∈ H, Formula.satisfies_isTransitive_iff(Q) → p ∈ Q → ∀ a ∈ T, a ∈ Q⟫

theorem gh_st_inside_seed_delta {n} (H S x T : Term n) : (ghSTInsideSeed_m H S x T).IsDelta0 :=
  .conj (.mem ..) (.existsMem _ (.conj (pair0_delta_l ..) (.conj (Formula.isTransitive_delta0 _)
    (.conj (.mem ..) (.forallMem _ (.imp (Formula.isTransitive_delta0 _)
      (.imp (.mem ..) (.forallMem _ (.mem ..)))))))))

set_predicate GhSTInTest / ghSTInTest_m (H S x y) in M using Z.1, K :=
  ⟪∃ T ∈ H, GhSTInsideSeed(H,S,x,T) ∧ ∃ t ∈ H, la0_sat_l(T,t,y)⟫

theorem gh_st_in_test_delta {n} (H S x y : Term n) : (ghSTInTest_m H S x y).IsDelta0 :=
  .existsMem _ (.conj (gh_st_inside_seed_delta ..) (.existsMem _ (la0_delta_l ..)))

variable {w η H S ξ x T y : M.Domain}
   (hw : M.IsOmega w) (card : M.IsCardinal J η) (we : M.mem w η)
   (hh : H_d J η H) (xe : M.mem ξ η) (sub : M.MemberSubset S ξ)
   (fx : M.IsSetFunctionFromTo J x w w)

include hw card we hh xe sub fx in
theorem gh_st_inside_seed :
    GhSTInsideSeed (M:=M) H S x T ↔ Seed (M:=M) S x T := by
  constructor
  · rintro ⟨_,p,_,pair,tr,pt,small⟩
    obtain ⟨A,h⟩ := seed_exists Z S x
    have ah := gh_st_hereditary_seed Z hw card we hh xe sub fx h
    obtain ⟨p',pair',tc⟩ := h
    have eq : p = p' := Z.1.eq_of_same_members _ _ fun a => (pair a).trans (pair' a).symm
    subst p'
    exact ⟨p,pair,tr,pt,fun B tb pb u ut =>
      tc.2.2 B tb pb u (small A ah tc.1 tc.2.1 u ut)⟩
  intro seed
  have th := gh_st_hereditary_seed Z hw card we hh xe sub fx seed
  obtain ⟨p,pair,tc⟩ := seed
  exact ⟨th,p,ZF.h_transitive_l J Z hh T th p tc.2.1,pair,tc.1,tc.2.1,
    fun Q _ => tc.2.2 Q⟩

include hw card we hh xe sub fx in
theorem gh_st_bounded_relative (fy : M.IsSetFunctionFromTo J y w w) :
    GhSTInTest (M:=M) H S x y ↔ GhSIn S x y := by
  constructor
  · rintro ⟨T,_,seed,hit⟩
    exact (gh_st_hereditary_real Z hw card we hh xe sub fx
      ((gh_st_inside_seed Z hw card we hh xe sub fx).mp seed) fy).mpr hit
  intro hit
  obtain ⟨T,seed⟩ := seed_exists Z S x
  have ok := (gh_st_inside_seed Z hw card we hh xe sub fx).mpr seed
  exact ⟨T,ok.1,ok,(gh_st_hereditary_real Z hw card we hh xe sub fx seed fy).mp hit⟩

#print axioms gh_st_inside_seed_delta
#print axioms gh_st_in_test_delta
#print axioms gh_st_inside_seed
#print axioms gh_st_bounded_relative
end UltimateL.Intro.RankMarker
