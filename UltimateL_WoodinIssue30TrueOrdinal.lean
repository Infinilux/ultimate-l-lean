import UltimateL_WoodinIssue30ElementaryLift
/-!
# Issue 30: recover the true ordinal, not the image ordinal

The common universe contains a representation of the small map
only on strict predecessors of β. Its internal Foundation rules
out v(j β) ∈ u(β) by descending through a represented bad point.
Fullness of v then supplies the actual β on the right. No external
well-foundedness or assumption that j fixes β is needed.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.RankMarker
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)


include Z in
theorem issue30_large_support (w S β : M.Domain) :
    ∃ X, M.TransitiveSet X ∧ M.MemberSubset w X ∧ M.MemberSubset S X ∧ M.MemberSubset β X := by
  obtainₛ D, un := ⟪S ∪ β⟫
  obtain ⟨X,tr,wx,dx⟩ := issue30_support_exists Z w D
  exact ⟨X,tr,wx,fun a h => dx a ((un a).mpr (.inl h)),fun a h => dx a ((un a).mpr (.inr h))⟩

set_predicate Issue30Ord / issue30Ord_m (a) in M using (ZF.modelsKP Z) :=
  ⟪KP.ord0_sat_l(a)⟫

variable {V N : Structure.{0}} (ZV : V.Models ZF) (ZN : N.Models ZF)
  (u : FullMap M N) (v : FullMap V N) {j : M.Domain → V.Domain} (el : Elementary j)
include el Z ZV

theorem issue30_elem_ordinal {β : M.Domain} (ob : M.IsOrdinal β) : V.IsOrdinal (j β) := by
  let ρ : Env M 1 := ⟨fun _ => β,fun _ => β⟩
  apply (issue30Ord_sat_l ZV (image_env_l j ρ) (.bound 0)).mp
  apply (el _ (issue30Ord_m_freeClosed _ rfl) ρ).mp
  exact (issue30Ord_sat_l Z ρ (.bound 0)).mpr ob

include ZN in
theorem issue30_true_ordinal {β : M.Domain} {J : N.Domain} (ob : M.IsOrdinal β)
    (fn : Structure.IsSetFunction (kp_pair_l (ZF.modelsKP ZN)) J)
    (represented : ∀ α, M.mem α β → Entry_d N (u.map α) (v.map (j α)) J) :
    ∃ δ, V.IsOrdinal δ ∧ u.map β = v.map δ ∧ (δ = j β ∨ V.mem δ (j β)) := by
  have ov := issue30_elem_ordinal Z ZV el ob
  have ou := (KP.kp_ord_image_l (ZF.modelsKP Z) (ZF.modelsKP ZN) u.map u.inj u.full).mp ob
  have oj := (KP.kp_ord_image_l (ZF.modelsKP ZV) (ZF.modelsKP ZN) v.map v.inj v.full).mp ov
  rcases ou.trichotomy ZN.1 oj (KP.difference_exists_d (ZF.modelsKP ZN))
      (KP.intersection_exists_d (ZF.modelsKP ZN) _ _) with eq|lt|gt
  · exact ⟨j β,ov,ZN.1.eq_of_same_members _ _ eq,.inl rfl⟩
  · obtain ⟨δ,db,eq⟩ := (v.full _ _).mp lt
    exact ⟨δ,ov.mem db,eq.symm,.inr db⟩
  · exfalso
    obtainₛ D, bad := ⟪a ∈ u.map β | ∃ b ∈ a, entry_sat_l(a,b,J)⟫
    have step {α : M.Domain} (ab : M.mem α β) (eq : u.map α = v.map (j β)) :
        N.mem (u.map α) D := by
      have less := v.mem.mpr ((issue30_elem_mem el α β).mp ab)
      rw [← eq] at less
      exact (bad _).mpr ⟨u.mem.mpr ab,_,less,represented α ab⟩
    obtain ⟨α,ab,eq⟩ := (u.full _ _).mp gt
    obtain ⟨a,ad,minimal⟩ := KP.mem_minimal_exists_d (ZF.modelsKP ZN) ⟨_,step ab eq⟩
    obtain ⟨au,b,ba,edge⟩ := (bad a).mp ad
    obtain ⟨r,rb,rfl⟩ := (u.full _ _).mp au
    obtain rfl := fn.2 _ _ _ (represented r rb) edge
    obtain ⟨s,sr,es⟩ := (u.full _ _).mp ba
    have sb := ob.transitive r rb s sr
    have smaller := v.mem.mpr ((issue30_elem_mem el s r).mp sr)
    rw [← es] at smaller
    exact minimal (u.map s) ((bad _).mpr ⟨u.mem.mpr sb,_,smaller,represented s sb⟩) (u.mem.mpr sr)

#print axioms issue30_large_support
#print axioms issue30_true_ordinal
end UltimateL.Intro.WeakCollapse
