import UltimateL_WoodinGHNativePresentedCarrier
import UltimateL_WoodinGHPresentedPairLayer
/-! One actual homogeneous full-domain diagram for T together with
every unordered pair {S,x}, x in T. Does not select separate diagrams
for the uncountably many x. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R θ f g T S : M.Domain} (real : Baire_d J w R)
    (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ) (idx : Kc_index_d J w f g)

include real ad dc th idx in
set_option maxHeartbeats 1100000 in
theorem gh_native_star_pair_successor (car : GhNativeCarrier Z w R θ f g T) (st : M.mem S T) :
    ∃ U, GhNativeCarrier Z w R θ f g U ∧
      ∀ z, M.mem z U ↔ M.mem z T ∨ ∃ x, M.mem x T ∧ ∀ y, M.mem y z ↔ y=S ∨ y=x := by
  classical
  obtain ⟨E,P,F,pres,wf,rd,edge,anchors⟩ := car
  obtain ⟨s,sr,sS⟩ := wf.onto S st
  let rel a b := Rd_entry_d a b P
  let rule k b := GhAdjEq (M := M) R rel b s ∨ GhAdjEq (M := M) R rel b k
  have ep : GhBinaryTest Z w R θ rel := @gh_presented_edges_pc _ Z w R θ f g E real ad dc th _ pres rd
  have eqp : GhBinaryTest Z w R θ (GhAdjEq (M := M) R rel) := @gh_adj_eq_pointclass _ Z w R θ real ad dc th _ @ep
  have rp : GhBinaryTest Z w R θ rule := by
    obtain ⟨l,r,co⟩ := gh_coordinates Z real
    have top := gh_pc_unconditional_top Z real ad dc th
    intro A B na nb
    have one := gh_pc_ex Z real ad dc th co (body := fun x m => m=s ∧ GhAdjEq (M := M) R rel (B x) m)
      (gh_pc_and Z real ad dc th (gh_pc_const Z real ad dc th top co.2.1 s)
        (eqp (gh_real_comp Z real nb co.1) co.2.1))
    have one' := gh_pc_congr Z one (k := fun x => GhAdjEq (M := M) R rel (B x) s)
      (fun _ _ => ⟨fun ⟨_,_,e,p⟩ => e ▸ p,fun p => ⟨s,sr,rfl,p⟩⟩)
    exact gh_pc_or Z real ad dc th one' (eqp nb na)
  have make k (kr : M.mem k R) : ∃ z, ∀ x, Rd_entry_d k x F → ∀ y, M.mem y z ↔ y=S ∨ y=x := by
    obtain ⟨x,_,kx⟩ := wf.function.2.1 k kr
    obtain ⟨z,h⟩ := KP.exists_pair K S x
    exact ⟨z,fun t kt => (fn0_function_l K wf.function).1.2 k x t kx kt ▸ h⟩
  let u k := if h : M.mem k R then (make k h).choose else S
  have law k (kr : M.mem k R) x (kx : Rd_entry_d k x F) y : M.mem y (u k) ↔ y=S ∨ y=x := by
    simpa [u,kr] using (make k kr).choose_spec x kx y
  have us k (kr : M.mem k R) : M.MemberSubset (u k) T := by
    obtain ⟨x,xt,kx⟩ := wf.function.2.1 k kr
    intro y yk
    rcases (law k kr x kx y).mp yk with rfl|rfl <;> assumption
  have new' k b z (kr : M.mem k R) (bz : Rd_entry_d b z F) : rule k b ↔ M.mem z (u k) := by
    obtain ⟨x,_,kx⟩ := wf.function.2.1 k kr
    exact (or_congr (gh_adj_eq_value Z wf edge bz sS) (gh_adj_eq_value Z wf edge bz kx)).trans (law k kr x kx z).symm
  obtain ⟨U,X,Q,H,p,un,wc,rd',ed',keep⟩ := gh_adjoin_subset_family_total Z real ad dc th idx wf edge us new' @ep @rp
  refine ⟨U,⟨X,Q,H,p,wc,rd',ed',fun x a xr xa => keep x a x xr xa (anchors x a xr xa)⟩,?_⟩
  intro z
  refine (un z).trans (or_congr_right ⟨?_,?_⟩)
  · rintro ⟨k,kr,rfl⟩
    obtain ⟨x,xt,kx⟩ := wf.function.2.1 k kr
    exact ⟨x,xt,law k kr x kx⟩
  · rintro ⟨x,xt,p⟩
    obtain ⟨k,kr,kx⟩ := wf.onto x xt
    exact ⟨k,kr,Z.1.eq_of_same_members _ _ fun y => (p y).trans (law k kr x kx y).symm⟩

#print axioms gh_native_star_pair_successor
end UltimateL.Intro.RankMarker
