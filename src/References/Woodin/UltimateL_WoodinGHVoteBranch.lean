import UltimateL_WoodinGHVoteUnmixed

/-! Transfer a single successful evaluation through a single vote
reduction. The column hypothesis is pointwise. Only false queries
on the chosen branches can require the mixing test. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded
variable {w R E X Y D U A B C L P Q G H T W N F S f g a b c n i j r x y z η θ : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
open Pmax InnerModel.Relative

theorem gh_ready_of_false_queries {a b : GhQueryCondition M}
    (step : ∀ {n} (q : Rt_form_m (n+1)) (v : Fin n → M.Domain),
      (∀ y, M.mem y R → ¬ Rt_truth_d E R q (Fin.cases y v)) → a q v → b q v)
    {k} (p : Rt_form_m k) (v : Fin k → M.Domain)
    (ready : GhVoteReady (M := M) E R a p v) : GhVoteReady (M := M) E R b p v := by
  induction p with
  | falsum | equal | member | holds | bounded => exact True.intro
  | neg p ih =>
    rw [GhVoteReady] at ready ⊢
    exact ih v ready
  | conj p q ih jh =>
    rw [GhVoteReady] at ready ⊢
    rcases ready with ⟨h,k⟩|⟨no,h⟩|⟨no,k⟩
    · exact .inl ⟨ih v h,jh v k⟩
    · exact .inr (.inl ⟨no,ih v h⟩)
    · exact .inr (.inr ⟨no,jh v k⟩)
  | existsR p ih =>
    rw [GhVoteReady] at ready ⊢
    rcases ready with ⟨x,xr,yes,h⟩|⟨g,all⟩
    · exact .inl ⟨x,xr,yes,ih _ h⟩
    by_cases pos : ∃ x, M.mem x R ∧ Rt_truth_d E R p (Fin.cases x v)
    · obtain ⟨x,xr,yes⟩ := pos
      exact .inl ⟨x,xr,yes,ih _ (all x xr)⟩
    exact .inr ⟨step p v (fun x xr yes => pos ⟨x,xr,yes⟩) g,fun x xr => ih _ (all x xr)⟩
  | forallR p ih =>
    rw [GhVoteReady] at ready ⊢
    rcases ready with ⟨x,xr,no,h⟩|⟨g,all⟩
    · exact .inl ⟨x,xr,no,ih _ h⟩
    by_cases neg : ∃ x, M.mem x R ∧ ¬ Rt_truth_d E R p (Fin.cases x v)
    · obtain ⟨x,xr,no⟩ := neg
      exact .inl ⟨x,xr,no,ih _ (all x xr)⟩
    exact .inr ⟨step (.neg p) v (fun x xr no => neg ⟨x,xr,no⟩) g,fun x xr => ih _ (all x xr)⟩

def GhBranchCheck (w X E U R G f : M.Domain) : GhQueryCondition M :=
  fun p v => (∀ y, M.mem y R → ¬ Rt_truth_d E R p (Fin.cases y v)) →
    GhUnmixedQuery (M := M) w X U R G f p v

include real ad dc in
set_option maxHeartbeats 1800000 in
theorem gh_solution_of_one_vote (th : Theta J R θ)
    (space : Fseq_space_d J w P D) (nw : M.mem n w) (xs : Rq_words_d n P X)
    (u : Maximal_d (ℳ := M) X U) (cc : FilterZF.Cc_d w X U)
    (map : Map (M := M) w R f)
    (red : ∀ x, M.mem x R → ∀ y, M.mem y R → Rd_entry_d x y f →
      (M.mem x E ↔ GhVote (M := M) G y U))
    (cols : ∀ d, M.mem d D → ∀ Y, GhChartColumn (M := M) R G d Y → GhPresented Z w R θ Y)
    {k} (p : Rt_form_m k) (v : Fin k → M.Domain) (vr : ∀ i, M.mem (v i) R)
    (yes : Rt_truth_d E R p v)
    (ready : GhVoteReady (M := M) E R (GhBranchCheck w X E U R G f) p v) :
    ∃ d Y, M.mem d X ∧ GhWordSlice (M := M) R G f d Y ∧
      GhPresented Z w R θ Y ∧ Rt_truth_d Y R p v := by
  have ok : GhVoteReady (M := M) E R (GhFixedAnswer U R G f) p v :=
    gh_ready_of_false_queries (fun q t no guard =>
      gh_fixed_of_unmixed Z real dc u cc q t (guard no)) p v ready
  have large := (gh_vote_of_ready Z u map red p v vr ok).mp yes
  obtain ⟨d,Y,dx,sl,pass⟩ := gh_slice_witness Z u large
  exact ⟨d,Y,dx,sl,gh_presented_slice Z real ad dc th map
    (cols d (gh_words_inside Z space nw xs d dx)) sl,pass⟩

#print axioms gh_ready_of_false_queries
#print axioms gh_solution_of_one_vote
end UltimateL.Intro.RankMarker
