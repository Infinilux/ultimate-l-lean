import UltimateL_WoodinGHSuccessorSeedNorm

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

/- With a successor-cardinal first failure, a single short seed covers the
endpoint itself. Parameter φ is the actual original formula, not a
surrogate. This theorem assumes the native graph has a κ-tree. -/
set_option maxHeartbeats 1400000 in
theorem gh_successor_exit_all_original_roots {w R θ κ α : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (ko : M.IsOrdinal κ) (earlier : ∀ i, M.mem i κ → GhUnionClosed Z w R θ i)
    (fail : ¬ GhUnionClosed Z w R θ κ) (short : M.mem α κ) (card : M.IsInfiniteCardinal J w α)
    (succ : M.IsHartogsNumber J κ α) :
    ∃ B S, GhPresented Z w R θ B ∧ M.MemberSubset B R ∧ Seed (M:=M) B R S ∧
      ∀ {Q N T E x f g}, M.IsCartesianProduct J Q w κ → Fseq_space_d J w Q N →
      Tree_d (M:=M) N T → M.MemberSubset E R →
      (∀ y, M.mem y R → (Tp_projection_d J w w Q N T y ↔ M.mem y E)) →
      M.mem x R → Kc_index_d J w f g → ∀ (φ : Formula 1 2) (cl : φ.FreeClosed),
      Rt_truth_d E R (ghTraceReal φ cl) (fun i => [x,f,g].get i) → GhNamedOriginalRoot Z R θ S x φ := by
  obtain ⟨kcard,_,loc,_,_⟩ := gh_exit_package Z real ad dc th ko earlier fail
  obtain ⟨z,_,zw⟩ := real.1.1.1
  obtain ⟨f,ff⟩ := card.2
  obtain ⟨a,ao,_⟩ := ff.1.2.2 z zw
  obtain ⟨B,S,pres,br,t,G,name,norm,onto⟩ := gh_seed_from_local_norm Z real loc short ⟨a,ao⟩
  obtain ⟨_,hName,hNorm,hOnto⟩ := gh_hartogs_norm_in_same_seed Z real ad t card succ name norm onto
  refine ⟨B,S,pres,br,t,?_⟩
  intro Q N T E x f g prod fs tree er proj xr idx φ cl pass
  exact gh_actual_tree_below_seed_norm_original_root Z real ad dc th br t xr idx er
    kcard hName hNorm hOnto prod fs tree proj φ cl pass

#print axioms gh_successor_exit_all_original_roots
end UltimateL.Intro.RankMarker
