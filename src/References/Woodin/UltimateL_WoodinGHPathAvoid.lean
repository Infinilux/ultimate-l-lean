import UltimateL_WoodinGHPathEscape

/-! Finite avoidance is proved by induction inside the structure.
The list is given by an injection into omega, so its inverse may be
partial. No enumeration of the underlying model is needed. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax

variable {w A F n m p t f g x y h i j T : M.Domain} (hw : M.IsOmega w)

variable (type : ∀ f x, Rd_entry_d (M:=M) f x F → Fn0_d w A f)
    (pool : ∀ p, M.mem p T ↔ (∃ n, M.mem n w ∧ Fn0_d n A p) ∧ GhLivePath (M:=M) F p)
variable (ha : Hod_d A) (od : Od_d F) (sep : GhPathSeparates (M:=M) w F)

set_predicate GhPathAvoid / ghPathAvoid_m (F h i p) in M :=
  ⟪∀ x, ∀ j ∈ i, rd_entry0_sat_l(x,j,h) → ¬ GhPathThrough(F,p,x)⟫

variable (uniq : ∀ x y i, Rd_entry_d (M:=M) x i h → Rd_entry_d y i h → x = y)

theorem gh_path_avoid_down (pt : M.MemberSubset p t) (avoid : GhPathAvoid (M:=M) F h i p) :
    GhPathAvoid (M:=M) F h i t :=
  fun x j ji xj path => avoid x j ji xj (gh_path_through_down pt path)

include Z hw type pool ha od sep uniq in
set_option maxHeartbeats 1400000 in
theorem gh_path_avoid (pt : M.mem p T) (iw : M.mem i w) :
    ∃ t, M.mem t T ∧ M.MemberSubset p t ∧ GhPathAvoid (M:=M) F h i t := by
  refine hw.induction (fun i => ∃ t, M.mem t T ∧ M.MemberSubset p t ∧
    GhPathAvoid (M:=M) F h i t) ?_ ?_ ?_ i iw
  · obtainₛ B,cut := ⟪k ∈ w | ∃ t ∈ T, p ⊆ t ∧ GhPathAvoid(F,h,k,t)⟫
    exact ⟨B,cut⟩
  · intro o zero
    exact ⟨p,pt,fun _ => id,fun _ j jo => (zero j jo).elim⟩
  intro n _ ih m sm
  obtain ⟨b,bt,pb,prior⟩ := ih
  by_cases hit : ∃ y, Rd_entry_d y n h
  · obtain ⟨y,yn⟩ := hit
    obtain ⟨c,ct,bc,no⟩ := gh_path_escape Z hw type pool ha od sep bt y
    refine ⟨c,ct,fun z hz => bc z (pb z hz),?_⟩
    intro x j jm xj path
    rcases (sm j).mp jm with jn|eq
    · exact (gh_path_avoid_down bc prior) x j jn xj path
    have e := Z.1.eq_of_same_members j n eq
    subst j
    exact no (uniq _ _ _ xj yn ▸ path)
  refine ⟨b,bt,pb,?_⟩
  intro x j jm xj path
  rcases (sm j).mp jm with jn|eq
  · exact prior x j jn xj path
  exact hit ⟨x,Z.1.eq_of_same_members j n eq ▸ xj⟩

#print axioms gh_path_avoid_down
#print axioms gh_path_avoid
end UltimateL.Intro.RankMarker
