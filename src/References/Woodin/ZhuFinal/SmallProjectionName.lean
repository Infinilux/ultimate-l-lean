import FixedMinimalShared
namespace UltimateL.RouteOrdGame
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open YesMetaZFC.Model.Forcing.Internal LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.UBScaleSource
variable {M N : Structure.{0}} (Z : M.Models ZF) (W : N.Models ZF) (e : FullMap N M)
local_alias "I" => kp_pair_l (ZF.modelsKP W)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
theorem name_of_small_projected_set {w R θ γ : N.Domain} {B : M.Domain} (real : Baire_d I w R)
    (same : Baire_d J (e.map w) (e.map R)) (ad : AD_d J) (th : Theta I R θ)
    (below : N.mem γ θ) (br : M.MemberSubset B (e.map R))
    (tree : GhOrdinaryProjection Z (e.map w) (e.map γ) B) :
    ∃ b, N.MemberSubset b R ∧ e.map b = B ∧ GhOrdinaryProjection W w γ b := by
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
  have wr := th.1.mem below
  obtainₛ b,rd := ⟪x ∈ R | Tp_projection_d(w,w,q,f,t,x)⟫ using I
  have bs := fun y hy=>((rd y).mp hy).1
  have source (x : N.Domain) (xr : N.mem x R) : N.mem x b ↔ M.mem (e.map x) B := by
    have fx := fn0_of_function_l (ZF.modelsKP W) ((real.2 x).mp xr)
    exact ((rd x).trans (and_iff_right xr)).trans ((gh_ordinal_tree_projection_absolute W Z e real.1 wr pq ff fs tiny).trans
      (law _ ((rq_fn_image_l W Z e.map e.inj e.full w w x).mp fx)))
  refine ⟨b,bs,Z.1.eq_of_same_members _ _ (fun y=>⟨?_,?_⟩),q,f,t,pq,ff,tiny,fun x fx=>?_⟩
  · intro yb
    obtain ⟨x,xb,rfl⟩ := (e.full b y).mp yb
    exact (source x (bs _ xb)).mp xb
  · intro yB
    obtain ⟨x,xr,rfl⟩ := (e.full R y).mp (br _ yB)
    exact e.mem.mpr ((source x xr).mpr yB)
  · exact ((rd x).trans (and_iff_right ((real.2 x).mpr (fn0_function_l (ZF.modelsKP W) fx)))).symm

#print axioms name_of_small_projected_set
end UltimateL.RouteOrdGame
