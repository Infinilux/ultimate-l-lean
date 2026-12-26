import UltimateL_WoodinGHNativePresentedCarrier

/-! A named, presented transitive layer can actually be adjoined as
one set value, without appealing to a global choice of names. This
is the container-adjunction step, not a Jensen limit construction. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

theorem gh_presented_adjoin_carrier_as_member {w R θ f g T : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (idx : Kc_index_d J w f g) (native : GhNativeCarrier Z w R θ f g T) :
    ∃ U, GhNativeCarrier Z w R θ f g U ∧
      (∀ x, M.mem x U ↔ M.mem x T ∨ x = T) := by
  obtain ⟨E,P,F,pres,wf,rd,edge,mark⟩ := native
  have ep : GhBinaryTest Z w R θ (fun a b => Rd_entry_d a b P) :=
    @gh_presented_edges_pc _ Z w R θ f g E real ad dc th _ pres rd
  have bp : GhBinaryTest Z w R θ (fun _ _ => True) := fun _ _ =>
    gh_pc_unconditional_top Z real ad dc th
  have sub k (_ : M.mem k R) : M.MemberSubset T T := fun _ => id
  have read k b y (_ : M.mem k R) (by' : Rd_entry_d b y F) : True ↔ M.mem y T :=
    iff_of_true trivial (wf.function.bound_l by').2
  obtain ⟨U,B,Q,H,bpres,ur,wf',rd',edge',same⟩ :=
    gh_adjoin_subset_family_total Z real ad dc th idx (u := fun _ => T) wf edge sub read @ep @bp
  have fr := (real.2 f).mpr (fn0_function_l K idx.fst)
  exact ⟨U,⟨B,Q,H,bpres,wf',rd',edge',fun x a xr p => same x a x xr p (mark x a xr p)⟩,
    fun x => (ur x).trans (or_congr_right
      ⟨fun ⟨_,_,eq⟩ => eq,fun eq => ⟨f,fr,eq⟩⟩)⟩

#print axioms gh_presented_adjoin_carrier_as_member
end UltimateL.Intro.RankMarker
