import UltimateL_WoodinGHPreparedRudFamily
import UltimateL_WoodinGHFixedBinaryLift
import UltimateL_WoodinGHStageLiftComposition
import YesMetaZFC.SetTheory.InnerModel.Rudimentary.Step
/-! Exact, common homogeneous diagram for one entire honest
thirteen-primitive rudimentary step of a presented pair-closed
carrier, with no extraneous output, plus pair-closure preparation
from any native starting carrier. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R θ f g S T : M.Domain} (real : Baire_d J w R)
 (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ) (idx : Kc_index_d J w f g)

include real ad dc th idx in
set_option maxHeartbeats 2000000 in
theorem gh_fixed_rud_step_of_pair_closed {F : M.Domain} (start : GhNativeAt Z w R θ f g T F) (st : M.mem S T)
    (pairs : ∀ x y, M.mem x T → M.mem y T → ∀ z, Pair_d M z x y → M.mem z T) :
    ∃ U H, Rd_step_d T U ∧ GhNativeAt Z w R θ f g U H ∧ GhStageLift Z w R θ f g F H := by
  obtain ⟨E,P,pres,wf,rd,ed,mark⟩ := gh_nativeAt_parts Z start
  obtain ⟨B,X,Q,H,xp,wc,rd',ed',mark',prep,h,hr,lift⟩ :=
    gh_native_all_fibers Z real ad dc th idx pres wf rd ed mark
  obtain ⟨e,emp,_⟩ := real.1.1.1
  have ep : GhBinaryTest Z w R θ (fun a b => Rd_entry_d a b Q) :=
    @gh_presented_edges_pc _ Z w R θ f g X real ad dc th _ xp rd'
  have subs k o (oo : GhRudOutcome (M:=M) T k o) : M.MemberSubset o B := by
    obtain ⟨a,b,c,at',bt,ct,op⟩ := oo
    exact gh_rud_values_have_support wf.transitive (fun _ t => t) pairs (fun t tt => (prep t).mpr (.inl tt))
      (fun x y t xt yt v => (prep t).mpr (.inr ⟨x,y,xt,yt,v⟩)) at' bt ct op
  obtain ⟨u,test,below,pc,read,all⟩ := gh_rud_family_menu Z real ad dc th idx
    (fun k => gh_prepared_rud_family Z real ad dc th idx emp hr wf wc ed' @ep lift k (subs k))
  obtain ⟨U,Y,P',H',yp,un,wc',rd'',ed'',keep,lift'⟩ :=
    gh_adjoin_subset_family_lift Z real ad dc th idx wc ed' below read @ep @pc
  have lift1 := gh_stage_lift_of_copy_tag Z real ad dc th idx (fn0_function_l K wf.function) (fn0_function_l K wc.function) ⟨h,hr,lift⟩
  have lift2 := gh_stage_lift_of_copy_tag Z real ad dc th idx (fn0_function_l K wc.function) (fn0_function_l K wc'.function) lift'
  refine ⟨U,H',?_,⟨Y,P',yp,wc',?_,ed'',fun x xr a xa => keep x a x xr xa (mark' x a xr xa)⟩,gh_stage_lift_comp Z real ad dc th idx lift1 lift2⟩
  case refine_2 =>
    intro a b
    exact (rd'' a b).trans (and_congr_right fun _ => and_congr_right fun _ => exists_congr fun _ => and_comm)
  intro t
  rw [un,← all,prep]
  constructor
  · rintro ((old|⟨x,y,xt,yt,v⟩)|(rfl|⟨k,hk⟩))
    · exact .inl old
    · exact .inr ⟨.fiber,x,y,x,xt,yt,xt,v⟩
    · refine .inr ⟨.diff,S,S,S,st,st,st,?_⟩
      exact fun v => ⟨fun ve => (emp v ve).elim,fun h => (h.2 h.1).elim⟩
    · exact .inr ⟨k,hk⟩
  · rintro (old|⟨k,v⟩)
    · exact .inl (.inl old)
    · exact .inr (.inr ⟨k,v⟩)

include real ad dc th idx in
theorem gh_rud_advance_in_hull {F C : M.Domain} (start : GhNativeAt Z w R θ f g T F) (st : M.mem S T)
    (closed : Rd_closed_d C) (tc : M.MemberSubset T C) :
    ∃ U H, GhNativeAt Z w R θ f g U H ∧ GhStageLift Z w R θ f g F H ∧
      M.MemberSubset U C ∧ M.MemberSubset T U ∧ ∀ z, Rd_value_d T z → M.mem z U := by
  obtain ⟨e,ee,ew⟩ := real.1.1.1
  obtain ⟨P,N,pc,pn,lift⟩ := gh_fixed_binary_pair_closure_lift Z real ad dc th idx start st ee ew
    (fun _ iw => @gh_omega_route_pointclass _ Z w R θ f g e real ad dc th idx _ iw)
  obtain ⟨U,H,step,uc,lift'⟩ := gh_fixed_rud_step_of_pair_closed Z real ad dc th idx pn (pc.1 S st) pc.2.1
  have incl : M.MemberSubset P C := pc.2.2 C tc (fun x y xc yc z pair => closed .pair x y x xc yc xc z pair)
  refine ⟨U,H,uc,gh_stage_lift_comp Z real ad dc th idx lift lift',?_,fun v vt => (step v).mpr (.inl (pc.1 v vt)),?_⟩
  · intro v vu; rcases (step v).mp vu with vp|⟨k,a,b,c,ap,bp,cp,op⟩
    · exact incl v vp
    · exact closed k a b c (incl a ap) (incl b bp) (incl c cp) v op
  · rintro z ⟨k,a,b,c,at',bt,ct,op⟩
    exact (step z).mpr (.inr ⟨k,a,b,c,pc.1 a at',pc.1 b bt,pc.1 c ct,op⟩)
#print axioms gh_rud_advance_in_hull
end UltimateL.Intro.RankMarker
