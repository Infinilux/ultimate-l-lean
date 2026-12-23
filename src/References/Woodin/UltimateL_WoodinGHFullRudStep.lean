import UltimateL_WoodinGHPreparedRudFamily
import UltimateL_WoodinGHBinaryOmegaAmalgamation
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
theorem gh_native_rud_step_of_pair_closed (start : GhNativeCarrier Z w R θ f g T) (st : M.mem S T)
    (pairs : ∀ x y, M.mem x T → M.mem y T → ∀ z, Pair_d M z x y → M.mem z T) :
    ∃ U, GhNativeCarrier Z w R θ f g U ∧ Rd_step_d T U := by
  obtain ⟨E,P,F,pres,wf,rd,ed,mark⟩ := start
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
  obtain ⟨U,Y,P',H',yp,un,wc',rd'',ed'',keep⟩ :=
    gh_adjoin_subset_family_total Z real ad dc th idx wc ed' below read @ep @pc
  refine ⟨U,⟨Y,P',H',yp,wc',rd'',ed'',fun x a xr xa => keep x a x xr xa (mark' x a xr xa)⟩,?_⟩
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
theorem gh_native_pair_then_full_rud_step (start : GhNativeCarrier Z w R θ f g T) (st : M.mem S T) :
    ∃ P U, GhBinaryPairClosure (M:=M) T P ∧ Rd_step_d P U ∧ GhNativeCarrier Z w R θ f g U := by
  obtain ⟨P,close,pc⟩ := gh_native_entire_binary_pair_closure Z real ad dc th idx start st
  obtain ⟨U,uc,step⟩ := gh_native_rud_step_of_pair_closed Z real ad dc th idx pc (close.1 S st) close.2.1
  exact ⟨P,U,close,step,uc⟩
#print axioms gh_native_rud_step_of_pair_closed
#print axioms gh_native_pair_then_full_rud_step
end UltimateL.Intro.RankMarker
