import UltimateL_WoodinIssue30ZipperLabel
/-!
# Issue 30: comparison through the true endpoint in a represented small diagram

W is the bounded ground; j:W→V is elementary. M is the original
pointed extension and K the small tower's pointed extension. The
three embeddings into N (and the ground-to-K map) are full-member
maps. W need not be a submodel of M. Only the tree and the ordinal
must be represented from the same W. A single witnessed graph on
the indicated support suffices to transport every earlier position.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.RankMarker
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)


variable {W V K N : Structure.{0}} (ZW : W.Models ZF) (ZV : V.Models ZF)
  (C : K.Models ZFC) (ZN : N.Models ZF)
  (d : FullMap M N) (e : FullMap K N)
  (u : FullMap W N) (v : FullMap V N) (l : FullMap V K)
  {j : W.Domain → V.Domain} (el : Elementary j)
local_alias "ZK" => ZFC.models_zf_l C
local_alias "IK" => kp_pair_l (ZF.modelsKP ZK)
local_alias "IW" => kp_pair_l (ZF.modelsKP ZW)
local_alias "IN" => kp_pair_l (ZF.modelsKP ZN)
include ZV el

set_option maxHeartbeats 2200000 in
theorem issue30_small_diagram {w L S h ξ y : M.Domain} {g : K.Domain}
    {a B T β X : W.Domain} {J : N.Domain}
    (left : Issue30TreeBase Z w L S) (fh : Structure.IsSetFunctionFromTo I h w w)
    (aw : W.IsOmega a) (space : Fseq_space_d IW a a B)
    (fg : Structure.IsSetFunctionFromTo IK g (l.map (j a)) (l.map (j a)))
    (common : ∀ t, e.map (l.map t) = v.map t)
    (tree : u.map T = d.map S) (place : u.map β = d.map ξ)
    (path : d.map h = e.map g)
    (tr : W.TransitiveSet X) (subw : W.MemberSubset a X)
    (subS : W.MemberSubset T X) (subβ : W.MemberSubset β X)
    (fn : Structure.IsSetFunction IN J)
    (represented : ∀ α, W.mem α X → W.IsOrdinal α → Entry_d N (u.map α) (v.map (j α)) J)
    (hit : Issue30AtRank Z w S h ξ y) :
    ∃ δ, V.IsOrdinal δ ∧ d.map ξ = v.map δ ∧ (δ = j β ∨ V.mem δ (j β)) ∧
      ∀ η, K.mem η (l.map δ) ∨ η = l.map δ →
        ∃ α, (M.mem α ξ ∨ α = ξ) ∧ d.map α = e.map η ∧
          ∃ x z, d.map x = e.map z ∧
            (∀ r, Issue30AtRank Z w S h α r ↔ r = x) ∧
            (∀ r, Issue30Virtual ZK (l.map (j a)) (l.map (j T)) g η r ↔ r = z) := by
  have ox : M.IsOrdinal ξ := by
    obtain ⟨_,_,_,_,_,pos,_⟩ := hit
    exact pos.1
  have ob : W.IsOrdinal β := by
    apply (KP.kp_ord_image_l (ZF.modelsKP ZW) (ZF.modelsKP ZN) u.map u.inj u.full).mpr
    rw [place]
    exact (KP.kp_ord_image_l (ZF.modelsKP Z) (ZF.modelsKP ZN) d.map d.inj d.full).mp ox
  obtain ⟨δ,od,dx,le⟩ := issue30_true_ordinal ZW ZV ZN u v el ob fn
    (fun i ib => represented i (subβ i ib) (ob.mem ib))
  have same := place.symm.trans dx
  have base := issue30_tree_base_common ZW ZN Z u d aw space tree left
  have aux := issue30_tree_base_elementary ZW ZV el base
  have right := issue30_tree_base_image ZV ZK l aux
  have move := issue30_lift_of_elementary ZW ZV ZN u v el aw base.2.2.1 tr subw subS fn represented
  have ew := (image_omega_kp_l u.map u.inj u.full ZW (ZF.modelsKP ZN) aw).eq_l ZN.1
    (image_omega_kp_l d.map d.inj d.full Z (ZF.modelsKP ZN) left.1)
  rw [ew,tree,← common (j T)] at move
  have segments := issue30_zipper_segment Z C ZN d e left right fh fg path move hit
  refine ⟨δ,od,same,le,?_⟩
  intro η earlier
  have endpoint := same.trans (common δ).symm
  rcases earlier with lt | rfl
  · have small := e.mem.mpr lt
    rw [← endpoint] at small
    obtain ⟨α,ax,eq⟩ := (d.full _ _).mp small
    exact ⟨α,.inl ax,eq,segments α (.inl ax) η eq⟩
  · exact ⟨ξ,.inr rfl,endpoint,segments ξ (.inr rfl) _ endpoint⟩

#print axioms issue30_small_diagram
end UltimateL.Intro.WeakCollapse
