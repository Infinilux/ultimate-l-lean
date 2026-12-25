import UltimateL_WoodinIssue30FixCondition
/-!
# Issue 30: cross-ground comparison from one represented small embedding

M is the left real-set reading model, W its bounded parameter
ground, K the small elementary image of W. They map fully into N.
No common pointed extension, order matching, address matching,
preassigned right endpoint, or identified right real set is input.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.RankMarker
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)


open Relative
variable {W K N : Structure.{0}} (ZW : W.Models ZF) (C : K.Models ZFC) (ZN : N.Models ZF)
  (d : FullMap M N) (u : FullMap W N) (v : FullMap K N)
  {j : W.Domain → K.Domain} (el : Elementary j) {ψ : Rt_form_m 4}
local_alias "ZK" => ZFC.models_zf_l C
local_alias "IK" => kp_pair_l (ZF.modelsKP ZK)
local_alias "IW" => kp_pair_l (ZF.modelsKP ZW)
local_alias "IN" => kp_pair_l (ZF.modelsKP ZN)
local_alias "τ" => issue30FiniteSchema ψ
local_alias "σ" => issue30PointedSchema τ
local_alias "addr" => issue30AddressSchema τ
local_alias "original" => issue30PositionSchema issue30MarkSchema addr
local_alias "target" => issue30PositionSchema issue30VirtualSchema addr

variable {w L S R p x f g ξ D : M.Domain} {Q : K.Domain}
  {a B T b c m n β X : W.Domain} {J : N.Domain}
  (left : Issue30TreeBase Z w L S) (aw : W.IsOmega a) (sp : Fseq_space_d IW a a B)
  (real : Baire_d I w R) (actual : Baire_d IK (j a) Q) (common : d.map R = v.map Q)
  (xr : M.mem x R) (fr : M.mem f R) (gr : M.mem g R)
  (tree : u.map T = d.map S) (place : u.map β = d.map ξ)
  (cond : u.map b = d.map p) (xx : u.map c = d.map x) (ff : u.map m = d.map f)
  (gg : u.map n = d.map g)
  (tr : W.TransitiveSet X) (subw : W.MemberSubset a X)
  (subS : W.MemberSubset T X) (subβ : W.MemberSubset β X)
  (fn : Structure.IsSetFunction IN J)
  (represented : ∀ α, W.mem α X → W.IsOrdinal α → Entry_d N (u.map α) (v.map (j α)) J)
  (psi : Issue30Psi Z σ original p S x f g ξ D)

include el left aw sp real actual common xr fr gr tree place cond xx ff gg tr subw subS subβ fn represented psi

set_option maxHeartbeats 2700000 in
theorem issue30_small_cross :
    ∃ δ F, K.IsOrdinal δ ∧ d.map ξ = v.map δ ∧ (δ = j β ∨ K.mem δ (j β)) ∧
      v.map F = d.map D ∧ Issue30Psi ZK σ target (j b) (j T) (j c) (j m) (j n) δ F := by
  have ox : M.IsOrdinal ξ := by
    obtain ⟨_,_,_,_,_,_,_,_,_,o,_⟩ := psi
    exact o
  have ob : W.IsOrdinal β := by
    apply (KP.kp_ord_image_l (ZF.modelsKP ZW) (ZF.modelsKP ZN) u.map u.inj u.full).mpr
    rw [place]
    exact (KP.kp_ord_image_l (ZF.modelsKP Z) (ZF.modelsKP ZN) d.map d.inj d.full).mp ox
  obtain ⟨δ,od,dx,le⟩ := issue30_true_ordinal ZW ZK ZN u v el ob fn
    (fun i ib => represented i (subβ i ib) (ob.mem ib))
  have base := issue30_tree_base_common ZW ZN Z u d aw sp tree left
  have right := issue30_tree_base_elementary ZW ZK el base
  have lift := issue30_lift_of_elementary ZW ZK ZN u v el aw base.2.2.1 tr subw subS fn represented
  obtain ⟨we,be⟩ := issue30_same_words ZW ZN u aw sp Z d left.1 left.2.1
  rw [we,tree] at lift
  have same := issue30_common_naturals ZW ZK ZN u v el aw fn
    (fun i iw => represented i (subw i iw) ((aw.isOrdinal (ZF.modelsKP ZW)).mem iw))
  have sub : W.MemberSubset b B := by
    apply (image_subset_iff_l u.map u.inj u.full).mp
    rw [cond,be]
    exact (image_subset_iff_l d.map d.inj d.full).mpr (issue30_psi_subset Z left psi)
  have pr := cond.symm.trans (issue30_fix_word_set ZW ZK ZN u v el same base sub)
  have hx := issue30_fix_old_real ZW ZK ZN u v el same Z d aw real xr xx
  have hf := issue30_fix_old_real ZW ZK ZN u v el same Z d aw real fr ff
  have hg := issue30_fix_old_real ZW ZK ZN u v el same Z d aw real gr gg
  have endpoint := place.symm.trans dx
  obtain ⟨F,eq,win⟩ := issue30_cross_model (C:=C) pr endpoint hx hf hg
    left right real actual common lift psi
  exact ⟨δ,F,od,endpoint,le,eq,win⟩


/- The old selected set is an image of an actual successful right
ground set. The same five-slot predicate is correct at once on all
points, not just the ones named by W. -/
set_option maxHeartbeats 2700000 in
theorem issue30_small_points :
    ∃ F, v.map F = d.map D ∧ K.MemberSubset F Q ∧
      GhFixedGoal (M:=K) (j c) (j m) (j n) F Q ∧
      (∀ z, (issue30VirtualReadSchema ψ).denote (issue30Args (j b) (j T) (j c) (j m) (j n)) z ↔
        N.mem (v.map z) (d.map D)) ∧
      ∀ y, M.mem y R → ∃ z, K.mem z Q ∧ d.map y = v.map z ∧
        ((issue30VirtualReadSchema ψ).denote (issue30Args (j b) (j T) (j c) (j m) (j n)) z ↔
          M.mem y D) := by
  obtain ⟨δ,F,_,_,_,eq,win⟩ := issue30_small_cross Z ZW C ZN d u v el left aw sp real actual
    common xr fr gr tree place cond xx ff gg tr subw subS subβ fn represented psi
  obtain ⟨sub,ok⟩ := (issue30_psi_identified ZK _ _ win win).2.2 (j a) Q actual
  have read (z : K.Domain) :
      (issue30VirtualReadSchema ψ).denote (issue30Args (j b) (j T) (j c) (j m) (j n)) z ↔
        N.mem (v.map z) (d.map D) := by
    rw [← eq,v.mem]
    apply (issue30Read_denote ZK σ target _ _ _ _ _ z).trans
    exact ⟨fun ⟨_,_,test,hit⟩ => (issue30_psi_identified ZK _ _ test win).2.1 ▸ hit,
      fun hit => ⟨δ,F,win,hit⟩⟩
  refine ⟨F,eq,sub,ok,read,?_⟩
  intro y yr
  have dy := d.mem.mpr yr
  rw [common] at dy
  obtain ⟨z,zq,zy⟩ := (v.full _ _).mp dy
  refine ⟨z,zq,zy.symm,?_⟩
  rw [read,zy,d.mem]

#print axioms issue30_small_cross
#print axioms issue30_small_points
end UltimateL.Intro.WeakCollapse
