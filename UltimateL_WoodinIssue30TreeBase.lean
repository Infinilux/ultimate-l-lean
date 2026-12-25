import UltimateL_WoodinIssue30TypedPull
/-!
# Issue 30: one old tree suffices for both sides of the small comparison

The hypotheses checked here are absolute through a common full
target and through an elementary image. Neither the bounded ground
nor the new target model has to supply a second well-ordering or
initial-segment comparison of all its real projections.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.RankMarker
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)


set_predicate Issue30TreeBase / issue30TreeBase_m (w L S) in M using Z, I, Z.1 :=
  ⟪Formula.satisfies_isOmega_iff(w) ∧ Fseq_space_d(w,w,L) ∧ Issue30Typed(w,S) ∧
    Issue30Closed(w,S) ∧ Issue30Fence(w,S,L)⟫

theorem issue30_tree_base {w L S : M.Domain} (hw : M.IsOmega w)
    (sp : Fseq_space_d I w w L) (dc : Dc_d I w) (good : Issue30GoodTree Z w S) :
    Issue30TreeBase Z w L S :=
  ⟨hw,sp,good.typed,good.closed,issue30_ground_fence Z hw sp dc good⟩

variable {N : Structure.{0}} (ZN : N.Models ZF)

theorem issue30_tree_base_elementary {j : M.Domain → N.Domain} (el : Elementary j)
    {w L S : M.Domain} (base : Issue30TreeBase Z w L S) :
    Issue30TreeBase ZN (j w) (j L) (j S) := by
  let ρ : Env M 3 := ⟨fun i => [w,L,S].get i,fun _ => w⟩
  apply (issue30TreeBase_sat_l ZN (image_env_l j ρ) (.bound 0) (.bound 1) (.bound 2)).mp
  apply (el _ (issue30TreeBase_m_freeClosed _ _ _ rfl rfl rfl) ρ).mp
  exact (issue30TreeBase_sat_l Z ρ (.bound 0) (.bound 1) (.bound 2)).mpr base

theorem issue30_tree_base_image (k : FullMap M N)
    {w L S : M.Domain} (base : Issue30TreeBase Z w L S) :
    Issue30TreeBase ZN (k.map w) (k.map L) (k.map S) := by
  obtain ⟨hw,sp,typed,closed,safe⟩ := base
  have kw := image_omega_kp_l k.map k.inj k.full Z (ZF.modelsKP ZN) hw
  exact ⟨kw,image_fseq_l Z ZN k.map k.inj k.full hw kw sp,
    issue30_typed_image Z ZN k typed,issue30_closed_image Z ZN k closed,issue30_fence_image Z ZN k safe⟩

theorem issue30_tree_base_pull (k : FullMap M N)
    {w L S : M.Domain} {v H : N.Domain}
    (hw : M.IsOmega w) (sp : Fseq_space_d I w w L)
    (base : Issue30TreeBase ZN v H (k.map S)) :
    Issue30TreeBase Z w L S := by
  obtain ⟨hv,fs,typed,closed,safe⟩ := base
  have kw := image_omega_kp_l k.map k.inj k.full Z (ZF.modelsKP ZN) hw
  have kl := image_fseq_l Z ZN k.map k.inj k.full hw kw sp
  obtain rfl := kw.eq_l ZN.1 hv
  obtain rfl := ZN.1.eq_of_same_members (k.map L) H (fun t => (kl t).trans (fs t).symm)
  exact ⟨hw,sp,issue30_typed_pull Z ZN k typed,issue30_closed_pull Z ZN k closed,
    issue30_fence_pull Z ZN k safe⟩

include ZN in
theorem issue30_tree_base_common {D : Structure.{0}} (ZD : D.Models ZF)
    (k : FullMap M N) (d : FullMap D N)
    {w L S : M.Domain} {a B T : D.Domain}
    (hw : M.IsOmega w) (sp : Fseq_space_d I w w L)
    (same : k.map S = d.map T) (src : Issue30TreeBase ZD a B T) :
    Issue30TreeBase Z w L S := by
  have tgt := issue30_tree_base_image ZD ZN d src
  rw [← same] at tgt
  exact issue30_tree_base_pull Z ZN k hw sp tgt

#print axioms issue30_tree_base_common
#print axioms issue30_tree_base_elementary
end UltimateL.Intro.WeakCollapse
