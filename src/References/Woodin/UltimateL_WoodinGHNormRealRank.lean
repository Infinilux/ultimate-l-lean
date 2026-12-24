import UltimateL_WoodinGHNormNativeRankCut
import YesMetaZFC.SetTheory.Descriptive.Coding.RootedShell
import YesMetaZFC.SetTheory.Descriptive.Topology.Space

/-! All Baire graphs have the same precise rank in the original model.
Consequently a witnessed native rank containing a set having even one
real member contains *all* subsets of the reals belonging to the carrier. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Descriptive
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 1800000

theorem gh_norm_baire_graph_rank {w x : M.Domain} (hw : M.IsOmega w) (fn : M.IsSetFunctionFromTo J x w w) :
    Rk_d J x w := by
  obtain ⟨H,rH⟩ := ZF.v_exists_l J Z (hw.isOrdinal K)
  refine ⟨H,rH,(rc_real_rank_l Z hw rH (fn0_of_function_l K fn)).1,?_⟩
  intro β W rank sub i iw
  obtain ⟨j,_,q,ij,qx⟩ := fn.2.2 i iw
  exact ZF.v_ordinal_height_l Z rank ((hw.isOrdinal K).mem iw)
    ((KPair_d.mem_l M ij (v_transitive_l J rank) (sub q qx)).1)

theorem gh_norm_real_subsets_native_rank {T α X R w Y z : M.Domain}
    (real : Baire_d J w R) (tr : M.TransitiveSet T) (xt : M.mem X T)
    (rank : Vr_d T α X) (yx : M.mem Y X) (zy : M.mem z Y) (zr : M.mem z R) :
    ∀ A, M.mem A T → M.MemberSubset A R → M.mem A X := by
  obtain ⟨V,hV⟩ := ZF.v_exists_l J Z (rank.ordinal_l xt)
  have cut := gh_norm_native_rank_cut Z tr xt rank hV
  obtain ⟨b,L,bα,rL,yL⟩ := (ZF.v_unfold_l J Z hV Y).mp ((cut Y (tr X xt Y yx)).mp yx)
  have wb := (ZF.rk_mem_l J Z (gh_norm_baire_graph_rank Z real.1 ((real.2 z).mp zr)) rL).mp (yL z zy)
  intro A au ar
  exact (cut A au).mpr ((ZF.v_unfold_l J Z hV A).mpr ⟨b,L,bα,rL,fun x xa =>
    (ZF.rk_mem_l J Z (gh_norm_baire_graph_rank Z real.1 ((real.2 x).mp (ar x xa))) rL).mpr wb⟩)

#print axioms gh_norm_baire_graph_rank
#print axioms gh_norm_real_subsets_native_rank
end UltimateL.Intro.RankMarker
