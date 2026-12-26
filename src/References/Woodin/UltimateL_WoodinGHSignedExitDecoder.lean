import UltimateL_WoodinGHExitUnionModel
import UltimateL_WoodinGHSignedExitUnion

/-! Uniform over the external choice of decoder formula. A signed
reduction to a first-exit union suffices to control the entire
decoded layer, even when the solution is represented by the negative side. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {w R θ κ x f g I A S Y E D H B U β : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (finite : Fseq_space_d J w w I) (mn : GhDegreeMinimum Z R I)
    (ok : M.IsOrdinal κ) (small : ∀ i, M.mem i κ → GhUnionClosed Z w R θ i)
    (bad : ¬ GhUnionClosed Z w R θ κ)
    (idx : Kc_index_d J w f g) (xr : M.mem x R)

variable {C T V : M.Domain}

include real dc th finite mn idx xr in
theorem gh_least_graph_in_any_solution (er : M.MemberSubset E R)
    (least : ∀ H, M.MemberSubset H R → GhFixedGoal (M:=M) x f g H R →
      EitherReduces (M:=M) w R E H)
    (t : Seed (M:=M) B R T) (br : M.MemberSubset B R)
    (φ : Formula 1 2) (cl : φ.FreeClosed)
    (yes : Rt_truth_d B R (ghTraceReal φ cl) (fun i => [x,f,g].get i)) : La_d T E := by
  have root := gh_actual_named_original_root Z real dc th br t xr idx br (t.contains_left Z) φ cl yes
  exact gh_least_graph_in_named_root Z real dc th finite idx xr er least br t
    (gh_canonical_root_of_any_named_root Z real dc th br t xr finite mn cl root)

include real ad dc th finite mn ok small bad idx xr in
theorem gh_signed_exit_generator
    (er : M.MemberSubset E R) (φ : Formula 1 2) (cl : φ.FreeClosed)
    (yes : Rt_truth_d E R (ghTraceReal φ cl) (fun i => [x,f,g].get i))
    (lev : GhLevelUnion Z w R θ κ H) (red : GhSignedReducible Z R I E H) :
    ∃ B S T, M.MemberSubset B R ∧ GhPresented Z w R θ B ∧ Seed (M:=M) B R S ∧
      M.TransitiveSet T ∧ (∃ st : M.mem S T, GhReadyAt (M:=M) S T st) ∧
      GhNativeRootDecoder (M:=M) T x φ ∧
      (∀ C, M.MemberSubset C R → M.mem C T → GhPresented Z w R θ C) ∧
      GhNamedOriginalRoot Z R θ S x decode := by
  obtain ⟨W,parts,un⟩ := lev
  obtain ⟨P,T,F,B,S,wf,read,edge,anchors,br,seed,⟨st,ready⟩,root⟩ :=
    (gh_trace_native_decoder_iff Z real dc idx xr er φ cl).mp yes
  have all C (cr : M.MemberSubset C R) (ct : M.mem C T) : GhPresented Z w R θ C := by
    apply Classical.byContradiction
    intro miss
    have ht := gh_jump_union_inside Z real ad dc th finite mn ok small bad cr seed
      wf.transitive st ready miss ct parts un
    exact gh_ready_literal_diagonal Z real idx wf read edge anchors seed st ready
      (gh_ready_under_signed_map Z real finite seed wf.transitive st ready ht er red)
  have bt : M.mem B T := by
    obtain ⟨p,pr,tc⟩ := seed
    exact wf.transitive S st B (tc.1 p tc.2.1 B ((pr B).mpr (.inl rfl)))
  have named := (gh_named_root_iff_named_generator Z real th seed xr φ cl).mpr
    ⟨B,S,T,seed.contains_left Z,br,seed,wf.transitive,⟨st,ready⟩,root⟩
  exact ⟨B,S,T,br,all B br bt,seed,wf.transitive,⟨st,ready⟩,root,all,
    gh_canonical_root_of_any_named_root Z real dc th br seed xr finite mn cl named⟩

include real ad dc th finite mn ok small bad idx xr in
theorem gh_decoder_of_closed_signed_exit (closed : GhPresentedSeedClosed Z w R θ)
    (er : M.MemberSubset E R) (φ : Formula 1 2) (cl : φ.FreeClosed)
    (yes : Rt_truth_d E R (ghTraceReal φ cl) (fun i => [x,f,g].get i))
    (lev : GhLevelUnion Z w R θ κ H) (red : GhSignedReducible Z R I E H) :
    ∃ C, M.MemberSubset C R ∧ GhFixedGoal (M:=M) x f g C R ∧ GhPresented Z w R θ C := by
  obtain ⟨_,_,_,_,bp,seed,_,_,_,_,named⟩ :=
    gh_signed_exit_generator Z real ad dc th finite mn ok small bad idx xr er φ cl yes lev red
  obtain ⟨C,cr,_,pres,pass⟩ :=
    gh_decoder_of_named_root_in_closed_seed Z real dc th closed bp seed xr idx decode decode_closed named
  exact ⟨C,cr,pass,pres⟩

#print axioms gh_least_graph_in_any_solution
#print axioms gh_signed_exit_generator
#print axioms gh_decoder_of_closed_signed_exit
end UltimateL.Intro.RankMarker
