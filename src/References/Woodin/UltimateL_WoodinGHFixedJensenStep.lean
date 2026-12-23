import UltimateL_WoodinGHStampAmalgamation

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

theorem gh_fixed_adjoin_self {w R θ f g T F : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (idx : Kc_index_d J w f g) (native : GhNativeAt Z w R θ f g T F) :
    ∃ U H, M.SuccessorOf U T ∧ GhNativeAt Z w R θ f g U H ∧ GhStageLift Z w R θ f g F H := by
  obtain ⟨E,P,pres,wf,rd,edge,mark⟩ := gh_nativeAt_parts Z native
  have ep : GhBinaryTest Z w R θ (fun a b => Rd_entry_d a b P) :=
    @gh_presented_edges_pc _ Z w R θ f g E real ad dc th _ pres rd
  have bp : GhBinaryTest Z w R θ (fun _ _ => True) := fun _ _ =>
    gh_pc_unconditional_top Z real ad dc th
  have sub k (_ : M.mem k R) : M.MemberSubset T T := fun _ => id
  have read k b y (_ : M.mem k R) (by' : Rd_entry_d b y F) : True ↔ M.mem y T :=
    iff_of_true trivial (wf.function.bound_l by').2
  obtain ⟨U,B,Q,H,bpres,ur,wf',rd',edge',same,copy⟩ :=
    gh_adjoin_subset_family_lift Z real ad dc th idx (u := fun _ => T) wf edge sub read @ep @bp
  have fr := (real.2 f).mpr (fn0_function_l K idx.fst)
  have lift := gh_stage_lift_of_copy_tag Z real ad dc th idx (fn0_function_l K wf.function) (fn0_function_l K wf'.function) copy
  refine ⟨U,H,?_,⟨B,Q,bpres,wf',?_,edge',fun x xr a p => same x a x xr p (mark x a xr p)⟩,lift⟩
  · intro x
    exact (ur x).trans (or_congr_right ⟨fun ⟨_,_,eq⟩ => eq ▸ (fun _ => Iff.rfl),
      fun he => ⟨f,fr,Z.1.eq_of_same_members x T he⟩⟩)
  · intro a b
    exact (rd' a b).trans (and_congr_right fun _ => and_congr_right fun _ => exists_congr fun _ => and_comm)

theorem gh_fixed_jensen_succ_lift {w R θ f g T F : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (idx : Kc_index_d J w f g) (native : GhNativeAt Z w R θ f g T F) :
    ∃ U H, Jh_step_d T U ∧ GhNativeAt Z w R θ f g U H ∧ GhStageLift Z w R θ f g F H := by
  obtain ⟨V,G,base,pg,up⟩ := gh_fixed_adjoin_self Z real ad dc th idx native
  obtain ⟨U,H,cl,pc,un⟩ := gh_fixed_rud_closure_lift Z real ad dc th idx pg
  exact ⟨U,H,⟨V,base,cl⟩,pc,gh_stage_lift_comp Z real ad dc th idx up un⟩

#print axioms gh_fixed_jensen_succ_lift
end UltimateL.Intro.RankMarker
