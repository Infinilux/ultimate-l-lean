import UltimateL_WoodinGHTreeBelowSeedTheta
import UltimateL_WoodinGHOmegaOneSeedNorm

/-! A concrete uncountable instance with no named-tree or named-surjection
hypothesis: every full-real seed sees every ambient ω₁-tree in ZF+AD. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

theorem gh_all_omega_one_tree_codes_in_every_seed {w R B S κ Q N T : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (t : Seed (M:=M) B R S)
    (hart : M.IsHartogsNumber J κ w) (prod : M.IsCartesianProduct J Q w κ)
    (fs : Fseq_space_d J w Q N) (sub : M.MemberSubset T N) : La_d S T := by
  obtain ⟨H,hs,fn,onto⟩ := gh_omega_one_norm_in_seed Z real ad t hart
  have suc := UltimateL.CoveringInternal.hartogs_omega Z real.1 hart
  have inf : M.IsInfiniteCardinal J w κ :=
    ⟨suc.1,ZF.exists_inclusionInjection Z J (hart.1.transitive.memberSubset suc.2.1)⟩
  exact gh_all_tree_codes_below_seed_norm Z real ad t inf hs fn onto prod fs sub

theorem gh_omega_one_suslin_actual_original_root {w R θ B S E x f g κ : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (br : M.MemberSubset B R) (t : Seed (M:=M) B R S)
    (xr : M.mem x R) (idx : Kc_index_d J w f g) (er : M.MemberSubset E R)
    (hart : M.IsHartogsNumber J κ w) (prj : GhOrdinaryProjection Z w κ E)
    (φ : Formula 1 2) (cl : φ.FreeClosed)
    (yes : Rt_truth_d E R (ghTraceReal φ cl) (fun i => [x,f,g].get i)) :
    GhNamedOriginalRoot Z R θ S x φ := by
  obtain ⟨Q,F,T,prod,fs,tree,read⟩ := prj
  exact gh_actual_named_tree_original_root Z real dc th br t xr idx er hart.1 prod fs tree
    (gh_all_omega_one_tree_codes_in_every_seed Z real ad t hart prod fs tree.1)
    (fun y yr => read y (fn0_of_function_l K ((real.2 y).mp yr))) φ cl yes

#print axioms gh_all_omega_one_tree_codes_in_every_seed
#print axioms gh_omega_one_suslin_actual_original_root
end UltimateL.Intro.RankMarker
