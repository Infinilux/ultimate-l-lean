import UltimateL_WoodinSTBoundedRelative

/-! Bounded syntax for the two exact relative Hartogs tests.
Quantifiers in the injectivity test are restricted to the source
and target ordinals using the typed graph itself. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


set_predicate GhSTInjection / ghSTInjection_m (F a b) in M using Z.1 :=
  ⟪fn0_sat_l(a,b,F) ∧ ∀ x ∈ a, ∀ y ∈ a, ∀ z ∈ b, rd_entry0_sat_l(x,z,F) →
    rd_entry0_sat_l(y,z,F) → Formula.satisfies_extensionalEq_iff_eq(x,y)⟫

theorem gh_st_injection_delta {n} (F a b : Term n) : (ghSTInjection_m F a b).IsDelta0 :=
  .conj (fn0_delta_l ..) (.forallMem _ (.forallMem _ (.forallMem _
    (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..) (.atom _ _ _))))))

theorem gh_st_injection {F a b : M.Domain} :
    GhSTInjection (M:=M) F a b ↔ M.IsSetInjectionFromTo J F a b := by
  constructor
  · rintro ⟨fn,inj⟩
    refine ⟨fn0_function_l K fn,fun x y z xz yz =>
      inj x (fn.bound_l xz).1 y (fn.bound_l yz).1 z (fn.bound_l xz).2 xz yz⟩
  exact fun ⟨fn,inj⟩ => ⟨fn0_of_function_l K fn,fun x _ y _ z _ => inj x y z⟩

set_predicate GhSTSmallSize / ghSTSmallSize_m (H T a b) in M using Z, K :=
  ⟪∃ F ∈ H, GhSTInjection(F,a,b) ∧ ∃ t ∈ H, la0_sat_l(T,t,F)⟫

set_predicate GhSTSmallNext / ghSTSmallNext_m (H T b c) in M using Z, K :=
  ⟪c ∈ H ∧ KP.ord0_sat_l(c) ∧ ¬ GhSTSmallSize(H,T,c,b) ∧ ∀ a ∈ c, GhSTSmallSize(H,T,a,b)⟫

set_predicate GhSTSmallTwo / ghSTSmallTwo_m (H T w c) in M using Z :=
  ⟪∃ b ∈ H, GhSTSmallNext(H,T,w,b) ∧ GhSTSmallNext(H,T,b,c)⟫

theorem gh_st_small_size_delta {n} (H T a b : Term n) : (ghSTSmallSize_m H T a b).IsDelta0 :=
  .existsMem _ (.conj (gh_st_injection_delta ..) (.existsMem _ (la0_delta_l ..)))

theorem gh_st_small_next_delta {n} (H T b c : Term n) : (ghSTSmallNext_m H T b c).IsDelta0 :=
  .conj (.mem ..) (.conj (KP.ord0_delta_l _) (.conj (.neg (gh_st_small_size_delta ..))
    (.forallMem _ (gh_st_small_size_delta ..))))

theorem gh_st_small_two_delta {n} (H T w c : Term n) : (ghSTSmallTwo_m H T w c).IsDelta0 :=
  .existsMem _ (.conj (gh_st_small_next_delta ..) (gh_st_small_next_delta ..))

theorem gh_st_small_size_iff {H T a b : M.Domain} :
    GhSTSmallSize (M:=M) H T a b ↔ GhSTInnerSize Z H T a b :=
  exists_congr fun _ => and_congr Iff.rfl (and_congr (gh_st_injection Z) Iff.rfl)

theorem gh_st_small_next_iff {H T b c : M.Domain} :
    GhSTSmallNext (M:=M) H T b c ↔ GhSTInnerNext Z H T b c :=
  and_congr Iff.rfl (and_congr Iff.rfl (and_congr (not_congr (gh_st_small_size_iff Z))
    (forall_congr' fun _ => imp_congr Iff.rfl (gh_st_small_size_iff Z))))

theorem gh_st_small_two_iff {H T w c : M.Domain} :
    GhSTSmallTwo (M:=M) H T w c ↔ GhSTInnerTwo Z H T w c :=
  exists_congr fun _ => and_congr Iff.rfl (and_congr (gh_st_small_next_iff Z) (gh_st_small_next_iff Z))

#print axioms gh_st_small_two_delta
#print axioms gh_st_small_two_iff
end UltimateL.Intro.RankMarker
