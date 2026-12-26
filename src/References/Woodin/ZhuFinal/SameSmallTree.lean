import OrdGameCommonAlphabet
import RouteFOneSided
import UltimateL_WoodinGHOrdinalTreeTrace
namespace UltimateL.RouteOrdGame
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open YesMetaZFC.Model.Forcing.Internal LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.UBScaleSource
variable {M N : Structure.{0}} (Z : M.Models ZF) (W : N.Models ZF) (e : FullMap N M)
local_alias "I" => kp_pair_l (ZF.modelsKP W)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

include W in
theorem paired_words_small {w γ μ Q F : N.Domain} (hw : N.IsOmega w)
    (h : BoundedGameCard e w γ μ) (pair : N.IsCartesianProduct I Q w γ)
    (fs : Fseq_space_d I w Q F) : N.CardinalLessOrEqual I F μ := by
  obtain ⟨δ,od,suc⟩ := KP.ordinal_successor_l (ZF.modelsKP W) h.ord
  have md := suc.predecessor_mem
  obtain ⟨κ,kd,inf,⟨j,ij⟩,_⟩ := ZF.common_cardinal_l I W od
    (ordinal_down_l (ZF.modelsKP W) (hw.isOrdinal (ZF.modelsKP W)) od h.omega md) md md
  have sho : N.CardinalLessOrEqual I γ κ :=
    ZF.exists_compositionInjection W I (ZF.exists_inclusionInjection W I h.alph).choose_spec ij
  have small := ZF.fseq_bound_l I W hw inf (ZF.infinite_product_l I W hw inf inf.2 sho pair) fs
  have sub : N.MemberSubset κ μ := ((suc κ).mp kd).elim (h.ord.transitive κ) (fun eq x hx=>(eq x).mp hx)
  exact ZF.exists_compositionInjection W I small.choose_spec (ZF.exists_inclusionInjection W I sub).choose_spec

/-- Preserve the actual ordinary projection of an externally supplied tree at its original alphabet.
No Choice/orderability of P(R) and no SCS of the payoff in the small model are used. -/
theorem same_small_tree_down {w R θ γ B : N.Domain} (real : Baire_d I w R)
    (same : Baire_d J (e.map w) (e.map R)) (ad : AD_d J) (th : Theta I R θ)
    (below : N.mem γ θ) (tree : GhOrdinaryProjection Z (e.map w) (e.map γ) (e.map B)) :
    GhOrdinaryProjection W w γ B := by
  obtain ⟨μ,_,h⟩ := bounded_game_card Z W e real same ad th below
  obtain ⟨Q,F,T,pr,fs,tr,law⟩ := tree
  obtain ⟨q,pq⟩ := ZF.exists_cartesianProduct W I w γ
  have ip := image_product_l (hEN:=Z.1) (hPN:=KP.exists_pair (ZF.modelsKP Z)) e.map e.inj e.full pq
  obtain rfl : Q=e.map q := Z.1.eq_of_same_members _ _ fun i=>(pr i).trans (ip i).symm
  obtain ⟨f,ff⟩ := ZF.fseq_space_exists_l I W real.1 q
  have iff' := image_fseq_l W Z e.map e.inj e.full real.1 same.1 ff
  obtain rfl : F=e.map f := Z.1.eq_of_same_members _ _ fun i=>(fs i).trans (iff' i).symm
  obtain ⟨t,rfl⟩ := bounded_subset_down Z W e (paired_words_small W e real.1 h pq ff).choose_spec h.powers tr.1
  have tiny : Tree_d f t := by
    refine ⟨fun s sm=>e.mem.mp (tr.1 _ (e.mem.mpr sm)),fun v vt s sf sv=>?_⟩
    exact e.mem.mp (tr.2 (e.map v) (e.mem.mpr vt) (e.map s) (e.mem.mpr sf)
      ((image_subset_iff_l e.map e.inj e.full).mpr sv))
  refine ⟨q,f,t,pq,ff,tiny,fun x fx=>?_⟩
  exact (gh_ordinal_tree_projection_absolute W Z e real.1 (th.1.mem below) pq ff fs tiny).trans
    ((law (e.map x) ((rq_fn_image_l W Z e.map e.inj e.full w w x).mp fx)).trans e.mem)

#print axioms paired_words_small
#print axioms same_small_tree_down
end UltimateL.RouteOrdGame
