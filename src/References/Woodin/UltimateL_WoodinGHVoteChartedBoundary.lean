import UltimateL_WoodinGHVoteColumnCover

/-! A tree need not project a solution to the decoder. It can
project any set at or above the first omitted signed Wadge degree,
provided that its alphabet carries a definable column chart. -/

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

variable {I : M.Domain}

def GhOrdinaryProjection (w P Y : M.Domain) : Prop :=
  ∃ Q H T, M.IsCartesianProduct J Q w P ∧ Fseq_space_d J w Q H ∧ Tree_d H T ∧
    ∀ x, Fn0_d w w x → (Tp_projection_d J w w Q H T x ↔ M.mem x Y)

include real ad dc in
theorem gh_solution_of_charted_projection (th : Theta J R θ) (pt : M.mem P θ)
    (sub : M.MemberSubset A R) (seed : Seed (M := M) A R S) (all : ∀ x, La_d S x)
    (minimum : ∀ T, Fseq_space_d J w w T → GhDegreeMinimum Z R T)
    {k} (p : Rt_form_m k) (v : Fin k → M.Domain) (vr : ∀ i, M.mem (v i) R)
    (er : M.MemberSubset E R) (yes : Rt_truth_d E R p v)
    (chart : GhDefinableChart Z w R θ P) (projection : GhOrdinaryProjection Z w P E) :
    ∃ Y, GhPresented Z w R θ Y ∧ Rt_truth_d Y R p v := by
  by_cases cover : GhMeasureCover Z w R P
  · obtain ⟨_,_,_,pair,space,tree,test⟩ := projection
    exact ⟨E,gh_wilson_tree Z dc real ad th pt pair space cover er tree test,yes⟩
  exact gh_solution_of_chart Z real ad dc p v vr th pt cover
    (gh_chart_tests_of_definable_columns Z real ad dc th sub seed all minimum chart _) er yes

def GhChartedBoundary : Prop :=
  ∃ (M : Structure.{0}) (Z : M.Models ZF) (w R θ A S I D : M.Domain),
    let J₀ := kp_pair_l (ZF.modelsKP Z)
    Baire_d J₀ w R ∧ AD_d J₀ ∧ Dc_d J₀ w ∧ Theta J₀ R θ ∧
    M.MemberSubset A R ∧ Seed (M := M) A R S ∧ (∀ y, La_d S y) ∧
    Fseq_space_d J₀ w w I ∧ GhDegreeMinimum Z R I ∧
    M.MemberSubset D R ∧ ¬ GhPresented Z w R θ D ∧
    (∀ Y, M.MemberSubset Y R → (GhPresented Z w R θ Y ↔ ¬ GhSignedReducible Z R I D Y)) ∧
    (∃ v : Fin 3 → M.Domain, (∀ i, M.mem (v i) R ∧ Od_d (v i)) ∧
      (∃ E, M.MemberSubset E R ∧ Rt_truth_d E R (ghTraceReal decode decode_closed) v) ∧
      ∀ (φ : Formula 1 2) (cl : φ.FreeClosed) Y, M.MemberSubset Y R →
        Rt_truth_d Y R (ghTraceReal φ cl) v → GhSignedReducible Z R I D Y) ∧
    ∀ P, M.mem P θ → GhDefinableChart Z w R θ P →
      GhMeasureCover Z w R P ∧
      ∀ Y, M.MemberSubset Y R → GhSignedReducible Z R I D Y → ¬ GhOrdinaryProjection Z w P Y

set_option maxHeartbeats 1800000 in
theorem gh_charted_boundary (bad : GhColumnBarrier) : GhChartedBoundary := by
  obtain ⟨M,Z,w,R,θ,real,ad,dc,th,⟨A,S,I,sub,seed,all,idx,mn⟩,
    ⟨v,vr,⟨E,er,yes⟩,miss⟩,cover⟩ := bad
  obtain ⟨D,dr,no,first⟩ := gh_first_omission Z real ad dc th idx mn er
    (miss decode decode_closed E yes)
  refine ⟨M,Z,w,R,θ,A,S,I,D,real,ad,dc,th,sub,seed,all,idx,mn,dr,no,first,
    ⟨v,vr,⟨E,er,yes⟩,?_⟩,?_⟩
  · intro φ cl Y yr sol
    exact Classical.byContradiction fun low => miss φ cl Y sol ((first Y yr).mpr low)
  intro P pt chart
  have covered := cover P pt chart
  refine ⟨covered,?_⟩
  rintro Y yr red ⟨_,_,_,pair,space,tree,test⟩
  exact (first Y yr).mp (gh_wilson_tree Z dc real ad th pt pair space covered yr tree test) red

theorem gh_separation_of_no_charted_boundary (no : ¬ GhChartedBoundary) :
    Derives ultimateZFC (negative traceSentence) :=
  gh_separation_of_no_column_barrier (fun bad => no (gh_charted_boundary bad))

#print axioms gh_solution_of_charted_projection
#print axioms gh_charted_boundary
#print axioms gh_separation_of_no_charted_boundary
end UltimateL.Intro.RankMarker
