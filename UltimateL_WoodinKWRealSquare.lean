import UltimateL_WoodinKWCoherent
import UltimateL_WoodinKWCommon

/-! The two maps out of a bounded extension agree on each of its
real graphs. This does not assume external well-foundedness,
standard natural numbers, or commutation on arbitrary names. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open UltimateL.Intro UltimateL.Sealing YesMetaZFC.Model.Forcing.Internal
open Internal FilterZF
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 680000
open LargeCardinal Pmax

variable {N : Structure.{0}} (C : N.Models ZFC)
local_alias "W" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP W)
variable (e : FullMap N M) {w Ω : M.Domain} (small : GhKWSmallPowers Z w Ω)

open UltimateL.Intro.WeakCollapse.OrdinaryTailProof
open UltimateL.Sealing.Levy UltimateL.Sealing.Levy.CheckedRows
open UltimateL.Intro.WeakCollapse.ProductLevy

theorem gh_kw_graph_agrees {A V : Structure.{0}} (ext : Extensional V)
    (f g : FullMap A V) {w x : A.Domain} (nat : ∀ n,A.mem n w → f.map n=g.map n)
    (fn : Fn0_d w w x) : f.map x=g.map x := by
  have same p (px : A.mem p x) : f.map p=g.map p := by
    obtain ⟨a,aw,b,bw,pair⟩ := fn.1 p px
    have h := image_kpair_l f.map f.full pair
    rw [nat a aw,nat b bw] at h
    exact kpair_unique_l V ext h (image_kpair_l g.map g.full pair)
  apply ext.eq_of_same_members
  intro p
  rw [f.full,g.full]
  exact exists_congr fun q => and_congr_right fun h => by rw [same q h]

include C
theorem gh_kw_real_square {V : Structure.{0}} (ext : Extensional V)
    {Q T P S : N.Domain} {G : N.Domain → Prop}
    (u : FullMap M V) (k : FullMap (extension_l N W P S P G) V)
    (old : ∀ b y,Gval_d N P S P G b y → k.map y=u.map (e.map b))
    (L : Cond_order_d N Q T Q) (gu : Generic_d N Q T Q (fun q => N.mem q Q ∧ G q))
    (l : FullMap (extension_l N W Q T Q (fun q => N.mem q Q ∧ G q)) M)
    (fix : ∀ b y,Gval_d N Q T Q (fun q => N.mem q Q ∧ G q) b y → l.map y=e.map b)
    {j} (keep : Keep W Q T P S (fun q => N.mem q Q ∧ G q) G j)
    {v : N.Domain} {a z : (extension_l N W Q T Q (fun q => N.mem q Q ∧ G q)).Domain}
    (own : Gval_d N Q T Q (fun q => N.mem q Q ∧ G q) v a) (fn : Fn0_d a a z) :
    k.map (j z)=u.map (l.map z) := by
  let H := fun q => N.mem q Q ∧ G q
  let E := extension_l N W Q T Q H
  let A := extension_l N W P S P G
  let t : FullMap E A := ⟨j,keep.inj,keep.full⟩
  obtain ⟨p,pg⟩ := gu.inhabited
  obtain ⟨i,ic,fi,ii⟩ := check_map_l L W gu pg
  have eq := (gval_check_map_l L W gu pg i ic v a).mp own
  subst a
  refine gh_kw_graph_agrees ext (t.composed k) (l.composed u) ?_ fn
  intro n hn
  obtain ⟨m,_,rfl⟩ := (fi v n).mp hn
  have h := (gval_check_map_l L W gu pg i ic m (i m)).mpr rfl
  have high : Gval_d N P S P G m (j (i m)) := by
    obtain ⟨q,s,gq,ck,val⟩ := h
    exact ⟨q,s,gq.2,ck,keep.values _ _ val⟩
  exact (old m _ high).trans (congrArg u.map (fix m _ h).symm)

#print axioms gh_kw_real_square
end UltimateL.Intro.RankMarker
