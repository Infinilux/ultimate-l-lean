import UltimateL_WoodinGHVoteObColumns

/-! In a countermodel, every alphabet admitting a chart with
uniformly definable column presentations has a real cover of its
countably complete measures. An internal table indexed by words is
one way of supplying the uniform parameter. -/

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

def GhDefinableChart (w R θ P : M.Domain) : Prop :=
  ∃ D G a, Fseq_space_d J w P D ∧ M.IsSetFunction J G ∧
    (∀ A, M.MemberSubset A D → ∃ r, M.mem r R ∧ Rd_entry_d r A G) ∧
    GhDefinableColumns Z w R θ G a D

theorem gh_definable_columns_of_table (fn : M.IsSetFunction J L)
    (table : ∀ d, M.mem d D → ∀ Y, GhChartColumn (M := M) R G d Y →
      ∃ P I F, Rd_entry_d d F L ∧ M.mem P θ ∧ Fseq_space_d J w w I ∧
        GhPresentation (M := M) w P I F ∧ GhAcceptedSet (M := M) w R P F Y) :
    GhDefinableColumns Z w R θ G L D := by
  intro d dd Y col
  obtain ⟨P,I,F,val,pt,idx,pres,law⟩ := table d dd Y col
  obtain ⟨b,pair⟩ := J.total L d
  exact ⟨b,pair,P,pt,I,F,idx,gh_table_entry_ob Z fn val pair,pres,law⟩

include real ad dc in
set_option maxHeartbeats 1900000 in
theorem gh_chart_tests_of_definable_columns (th : Theta J R θ) (sub : M.MemberSubset A R)
    (seed : Seed (M := M) A R S) (all : ∀ x, La_d S x)
    (minimum : ∀ T, Fseq_space_d J w w T → GhDegreeMinimum Z R T)
    (chart : GhDefinableChart Z w R θ P) (qs : List GhRealQuery) :
    GhChartTests Z w R θ P qs := by
  obtain ⟨D,G,a,space,fn,onto,cols⟩ := chart
  refine ⟨D,G,space,fn,onto,?_,?_⟩
  · intro d dd Y col
    obtain ⟨_,_,p,pt,I,F,idx,_,pres,law⟩ := cols d dd Y col
    exact ⟨p,pt,I,F,idx,pres,law⟩
  rintro n U f nw ⟨X,xs,u,_⟩ _ map
  have small : GhDefinableColumns Z w R θ G a X :=
    fun d dx => cols d (gh_words_inside Z space nw xs d dx)
  intro k p
  exact gh_slice_choice_of_columns Z real ad dc th sub seed all minimum u map u.1.2.1 small qs p

include real ad dc in
theorem gh_cover_of_definable_columns (th : Theta J R θ) (pt : M.mem P θ)
    (sub : M.MemberSubset A R) (seed : Seed (M := M) A R S) (all : ∀ x, La_d S x)
    (minimum : ∀ T, Fseq_space_d J w w T → GhDegreeMinimum Z R T)
    {k} (p : Rt_form_m k) (v : Fin k → M.Domain) (vr : ∀ i, M.mem (v i) R)
    (er : M.MemberSubset E R) (yes : Rt_truth_d E R p v)
    (miss : ∀ Y, Rt_truth_d Y R p v → ¬ GhPresented Z w R θ Y)
    (chart : GhDefinableChart Z w R θ P) : GhMeasureCover Z w R P := by
  apply Classical.byContradiction
  intro no
  obtain ⟨Y,pres,sol⟩ := gh_solution_of_chart Z real ad dc p v vr th pt no
    (gh_chart_tests_of_definable_columns Z real ad dc th sub seed all minimum chart _) er yes
  exact miss Y sol pres

def GhColumnBarrier : Prop :=
  ∃ (M : Structure.{0}) (Z : M.Models ZF) (w R θ : M.Domain),
    let J₀ := kp_pair_l (ZF.modelsKP Z)
    Baire_d J₀ w R ∧ AD_d J₀ ∧ Dc_d J₀ w ∧ Theta J₀ R θ ∧
    (∃ a S I, M.MemberSubset a R ∧ Seed (M := M) a R S ∧ (∀ y, La_d S y) ∧
      Fseq_space_d J₀ w w I ∧ GhDegreeMinimum Z R I) ∧
    (∃ v : Fin 3 → M.Domain, (∀ i, M.mem (v i) R ∧ Od_d (v i)) ∧
      (∃ E, M.MemberSubset E R ∧ Rt_truth_d E R (ghTraceReal decode decode_closed) v) ∧
      ∀ (φ : Formula 1 2) (cl : φ.FreeClosed) Y, Rt_truth_d Y R (ghTraceReal φ cl) v →
        ¬ GhPresented Z w R θ Y) ∧
    ∀ P, M.mem P θ → GhDefinableChart Z w R θ P → GhMeasureCover Z w R P

theorem gh_column_barrier (bad : GhVoteBarrier) : GhColumnBarrier := by
  obtain ⟨M,Z,w,R,θ,real,ad,dc,th,data,problem,_⟩ := bad
  refine ⟨M,Z,w,R,θ,real,ad,dc,th,data,problem,?_⟩
  obtain ⟨A,S,I,sub,seed,all,idx,mn⟩ := data
  obtain ⟨v,vr,⟨E,er,yes⟩,miss⟩ := problem
  have minimum : ∀ T, Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) w w T → GhDegreeMinimum Z R T := by
    intro T space
    obtain rfl := Z.1.eq_of_same_members I T (fun i => (idx i).trans (space i).symm)
    exact mn
  intro P pt chart
  exact gh_cover_of_definable_columns Z real ad dc th pt sub seed all minimum
    (ghTraceReal decode decode_closed) v (fun i => (vr i).1) er yes (miss decode decode_closed) chart

theorem gh_separation_of_no_column_barrier (no : ¬ GhColumnBarrier) :
    Derives ultimateZFC (negative traceSentence) :=
  gh_separation_of_no_vote_barrier (fun bad => no (gh_column_barrier bad))

#print axioms gh_definable_columns_of_table
#print axioms gh_chart_tests_of_definable_columns
#print axioms gh_cover_of_definable_columns
#print axioms gh_column_barrier
#print axioms gh_separation_of_no_column_barrier
end UltimateL.Intro.RankMarker
