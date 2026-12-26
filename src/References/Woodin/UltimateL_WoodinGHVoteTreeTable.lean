import UltimateL_WoodinGHVotePointTrees

/-! Interface for a partial table of trees indexed by words. The table
may depend on the query and on its real parameters. It suffices to
supply trees on a measure-one part of the successful words. -/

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

def GhSliceTreeTable (w U R G f : M.Domain) (qs : List GhRealQuery) : Prop :=
  ∀ {k} (p : Rt_form_m (k+1)), (⟨k,p⟩ : GhRealQuery) ∈ qs →
    ∀ v : Fin k → M.Domain, (∀ i, M.mem (v i) R) →
    GhSliceLarge (M := M) U R G f
      (fun Y => ∃ y, M.mem y R ∧ Rt_truth_d Y R p (Fin.cases y v)) →
    ∃ C L, M.mem C U ∧ M.IsSetFunction J L ∧ ∀ d, M.mem d C →
      ∃ η Q H T, Rd_entry_d d T L ∧ M.IsOrdinal η ∧ M.IsCartesianProduct J Q w η ∧
        Fseq_space_d J w Q H ∧ (∃ y, M.mem y R ∧ Tp_projection_d J w w Q H T y) ∧
        ∀ Y, GhWordSlice (M := M) R G f d Y →
          ∀ y, M.mem y R → Tp_projection_d J w w Q H T y → Rt_truth_d Y R p (Fin.cases y v)

include Z in
theorem gh_table_entry_ob {d t : M.Domain} (fn : M.IsSetFunction J L)
    (val : Rd_entry_d d T L) (pair : KPair_d M t L d) : Ob_d t T := by
  obtain ⟨ol,od⟩ := ob_pair_components_l Z t (ob_parameter_l Z t) pair
  let φ : UnarySchema 2 := ⟨closedₛ rd_entry0_m (.bound 2) .newest (.bound 1)⟩
  let ρ : Env M 2 := ⟨fun i => [L,d].get i,fun _ => d⟩
  apply ob_closed_l Z t φ ρ (Fin.cases ol (Fin.cases od (fun i => i.elim0)))
  intro z
  have law : φ.denote ρ z ↔ Rd_entry_d d z L := by
    simp only [φ,schema_eval,rd_entry0_sat_l Z.1]
    rfl
  exact law.trans ⟨fun dz => fn.2 d z T dz val,fun e => e.symm ▸ val⟩

theorem gh_slice_trees_of_table (u : Maximal_d (ℳ := M) X U)
    {qs} (table : GhSliceTreeTable Z w U R G f qs) : GhSliceTrees Z w U R G f qs := by
  intro k p hp v vr A au hit
  obtain ⟨C,L,cu,fn,spec⟩ := table p hp v vr ⟨A,au,hit⟩
  refine ⟨L,?_⟩
  intro B bu _
  obtain ⟨D,du,db,dc'⟩ := u.1.2.2.2 B C bu cu
  obtain ⟨d,dd⟩ := u.2.1 D du
  obtain ⟨η,Q,H,T,val,ord,pair,space,ne,good⟩ := spec d (dc' d dd)
  obtain ⟨b,pb⟩ := J.total L d
  obtain ⟨Y,sl⟩ := gh_word_slice Z R G f d
  exact ⟨d,Y,db d dd,sl,b,η,Q,H,T,pb,ord,pair,space,
    gh_table_entry_ob Z fn val pb,ne,good Y sl⟩

include real in
theorem gh_slice_choice_of_table (u : Maximal_d (ℳ := M) X U)
    {qs} (table : GhSliceTreeTable Z w U R G f qs) : GhSliceChoice Z U R G f qs :=
  gh_slice_choice_of_trees Z real u (gh_slice_trees_of_table Z u table)

include real dc in
theorem gh_solution_of_slice_trees {k} (p : Rt_form_m k) (v : Fin k → M.Domain)
    (vr : ∀ i, M.mem (v i) R) (yes : Rt_truth_d E R p v)
    (u : Maximal_d (ℳ := M) X U) (cc : FilterZF.Cc_d w X U)
    (map : Map (M := M) w R f)
    (red : ∀ x, M.mem x R → ∀ y, M.mem y R → Rd_entry_d x y f →
      (M.mem x E ↔ GhVote (M := M) G y U))
    (pres : GhSliceLarge (M := M) U R G f (GhPresented Z w R θ))
    (trees : GhSliceTrees Z w U R G f (ghRealQueries p)) :
    ∃ Y, GhPresented Z w R θ Y ∧ Rt_truth_d Y R p v := by
  have large := (gh_vote_truth Z real dc u cc map red p
    (gh_slice_choice_of_trees Z real u trees) v vr).mp yes
  obtain ⟨_,Y,_,_,sol,good⟩ := gh_slice_witness Z u ((gh_slice_and u).mpr ⟨large,pres⟩)
  exact ⟨Y,good,sol⟩

#print axioms gh_table_entry_ob
#print axioms gh_slice_trees_of_table
#print axioms gh_slice_choice_of_table
#print axioms gh_solution_of_slice_trees
end UltimateL.Intro.RankMarker
