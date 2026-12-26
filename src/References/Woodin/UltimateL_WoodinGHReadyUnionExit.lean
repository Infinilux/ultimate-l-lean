import UltimateL_WoodinGHReadyUnionBound
import UltimateL_WoodinGHClosedGenerator

/-! For a κ-union of presented sets passing a native decoder test,
either a single good seed handles ALL ordinary κ-tree decoders, or the
actual level generator is presented and one can replace the graph
by a presented graph for exactly the same formula. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R θ κ I W E f g x : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (finite : Fseq_space_d J w w I) (mn : GhDegreeMinimum Z R I)
    (ko : M.IsOrdinal κ) (earlier : ∀ i, M.mem i κ → GhUnionClosed Z w R θ i)
    (fail : ¬ GhUnionClosed Z w R θ κ)
    (localClosure : GhLevelTableAndCover Z w R)
    (parts : ∀ i, M.mem i κ → ∀ A, GhIndexCell (M:=M) R W i A → GhPresented Z w R θ A)
    (union : GhIndexUnion (M:=M) R W κ E)
    (idx : Kc_index_d J w f g) (xr : M.mem x R)
    (φ : Formula 1 2) (cl : φ.FreeClosed)
    (yes : Rt_truth_d E R (ghTraceReal φ cl) (fun i => [x,f,g].get i))

include real ad dc th finite mn ko earlier fail localClosure parts union idx xr yes in
set_option maxHeartbeats 1500000 in
theorem gh_ready_union_exit :
    GhAllTreeOriginalRoots Z w R θ κ ∨
      ∃ B S D, M.MemberSubset B R ∧ GhPresented Z w R θ B ∧ Seed (M:=M) B R S ∧
        GhNamedOriginalRoot Z R θ S x φ ∧ M.MemberSubset D R ∧ La_d S D ∧
        GhPresented Z w R θ D ∧ Rt_truth_d D R (ghTraceReal φ cl) (fun i => [x,f,g].get i) := by
  by_cases all : GhAllTreeOriginalRoots Z w R θ κ
  · exact .inl all
  right
  have er : M.MemberSubset E R := fun u h => ((union u).mp h).1
  obtain ⟨P,T,F,B,S,wf,rd,edge,anchors,br,seed,⟨st,ready⟩,root⟩ :=
    (gh_trace_native_decoder_iff Z real dc idx xr er φ cl).mp yes
  have pres : GhPresented Z w R θ B := by
    apply Classical.byContradiction
    intro miss
    obtain ⟨tab,cov⟩ := localClosure B S T br seed wf.transitive st ready
    exact gh_ready_literal_diagonal Z real idx wf rd edge anchors seed st ready
      (gh_ready_union_of_missed_parameter Z real ad dc th finite mn ko earlier fail all
        br seed wf.transitive st ready miss tab cov parts union)
  have name := (gh_named_root_iff_named_generator Z real th seed xr φ cl).mpr
    ⟨B,S,T,seed.contains_left Z,br,seed,wf.transitive,⟨st,ready⟩,root⟩
  have closed := (gh_exit_roots_or_seed_closed Z real ad dc th ko earlier fail).resolve_left all
  obtain ⟨D,dr,n,p,r⟩ := gh_decoder_of_named_root_in_closed_seed Z real dc th closed pres seed xr idx φ cl name
  exact ⟨B,S,D,br,pres,seed,name,dr,n,p,r⟩

include real ad dc th finite mn ko earlier fail localClosure parts union idx xr yes in
set_option maxHeartbeats 1200000 in
theorem gh_ready_exit_tree_and_union (tree : GhOrdinaryProjection Z w κ E) :
    ∃ B S, M.MemberSubset B R ∧ GhPresented Z w R θ B ∧ Seed (M:=M) B R S ∧
      GhNamedOriginalRoot Z R θ S x φ := by
  rcases gh_ready_union_exit Z real ad dc th finite mn ko earlier fail localClosure parts union idx xr φ cl yes
    with ⟨B,S,p,br,t,h⟩|⟨B,S,_,br,p,t,r,_⟩
  · obtain ⟨_,_,_,prod,fs,tree,proj⟩ := tree
    have er : M.MemberSubset E R := fun u h => ((union u).mp h).1
    exact ⟨B,S,br,p,t,h prod fs tree er (fun y yr => proj y (fn0_of_function_l K ((real.2 y).mp yr)))
      xr idx φ cl yes⟩
  · exact ⟨B,S,br,p,t,r⟩

#print axioms gh_ready_union_exit
#print axioms gh_ready_exit_tree_and_union
end UltimateL.Intro.RankMarker
