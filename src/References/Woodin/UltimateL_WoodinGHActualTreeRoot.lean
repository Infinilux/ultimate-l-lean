import UltimateL_WoodinGHNamedOriginalRoot
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


theorem gh_actual_named_tree_original_root {w R θ B S E x f g α Q F T : M.Domain}
    (real : Baire_d J w R) (dc : Dc_d J w) (th : Theta J R θ)
    (br : M.MemberSubset B R) (t : Seed (M:=M) B R S)
    (xr : M.mem x R) (idx : Kc_index_d J w f g) (er : M.MemberSubset E R)
    (op : M.IsOrdinal α) (prod : M.IsCartesianProduct J Q w α)
    (fs : Fseq_space_d J w Q F) (tree : Tree_d (M:=M) F T) (ts : La_d S T)
    (proj : ∀ y, M.mem y R → (Tp_projection_d J w w Q F T y ↔ M.mem y E))
    (φ : Formula 1 2) (cl : φ.FreeClosed)
    (yes : Rt_truth_d E R (ghTraceReal φ cl) (fun i => [x,f,g].get i)) :
    GhNamedOriginalRoot Z R θ S x φ :=
  gh_actual_named_original_root Z real dc th br t xr idx er
    (gh_named_ordinal_projection_in_seed Z real t op prod fs tree ts er proj) φ cl yes

/-- In the countable signed case tree names are not required in *any* seed.
The low collapse actually belongs to the requested model. -/
theorem gh_actual_countable_signed_original_root {w R θ B S E x f g P : M.Domain}
    (real : Baire_d J w R) (dc : Dc_d J w) (th : Theta J R θ)
    (br : M.MemberSubset B R) (t : Seed (M:=M) B R S)
    (xr : M.mem x R) (idx : Kc_index_d J w f g) (er : M.MemberSubset E R)
    (small : M.CardinalLessOrEqual J P w)
    (sign : GhOrdinaryProjection Z w P E ∨ ∃ D, Cm_d R E D ∧ GhOrdinaryProjection Z w P D)
    (φ : Formula 1 2) (cl : φ.FreeClosed)
    (yes : Rt_truth_d E R (ghTraceReal φ cl) (fun i => [x,f,g].get i)) :
    GhNamedOriginalRoot Z R θ S x φ :=
  gh_actual_named_original_root Z real dc th br t xr idx er
    (gh_countable_signed_in_seed Z real t small er sign) φ cl yes

#print axioms gh_actual_named_tree_original_root
#print axioms gh_actual_countable_signed_original_root
end UltimateL.Intro.RankMarker
