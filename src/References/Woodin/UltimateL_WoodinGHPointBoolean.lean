import UltimateL_WoodinGHPointProjection

/-! Finite Boolean closure for arbitrary homogeneous presentations, without definability of the input tables. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded Pmax
variable {w R θ P I F E D G U L A B p q d κ x y z f g a b s t n i j N : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    {h k : M.Domain → Prop} {l r : M.Domain → M.Domain}
    (index : Fseq_space_d J w w I)

include real ad dc th index in
set_option maxHeartbeats 1400000 in
theorem gh_pc_switch (zero : ∀ i, ¬ M.mem i d) (dw : M.mem d w)
    (a : GhPointclass Z w R θ h) (b : GhPointclass Z w R θ k) :
    GhPointclass Z w R θ (fun x =>
      (Rd_entry_d d d x → ¬ h x) ∧ (¬ Rd_entry_d d d x → ¬ k x)) := by
  obtain ⟨r,rt,one⟩ := gh_pc_above Z real ad dc th index a
  obtain ⟨s,st,two⟩ := gh_pc_above Z real ad dc th index b
  obtain ⟨p,small,rp,sp⟩ := gh_max_nat Z th.1 rt st
  obtain ⟨A,pa,left⟩ := one p small rp
  obtain ⟨B,pb,right⟩ := two p small sp
  obtain ⟨W,sw⟩ := gh_switch_table Z pa pb d
  obtain ⟨Y,read⟩ := gh_accepted_sets Z w R p
  refine ⟨Y W,⟨p,small,I,W,index,gh_switch_tower Z real.1 zero dw index pa pb sw,read W⟩,?_⟩
  intro x xf
  refine ((read W x).trans (and_iff_right ((real.2 x).mpr (fn0_function_l K xf)))).trans ?_
  have split := gh_switch_accept Z real.1 zero dw index pa pb sw xf
  by_cases hit : Rd_entry_d d d x
  · exact ((split.1 hit).trans (left x xf)).trans
      ⟨fun v => ⟨fun _ => v,fun m => (m hit).elim⟩,fun v => v.1 hit⟩
  · exact ((split.2 hit).trans (right x xf)).trans
      ⟨fun v => ⟨fun m => (hit m).elim,fun _ => v⟩,fun v => v.2 hit⟩

include Z in
theorem gh_pc_drop (hw : M.IsOmega w) (xf : Fn0_d w w x) (yf : Fn0_d w w y)
    (xy : GhTailPair (M := M) x y) :
    (∃ z, Fn0_d w w z ∧ GhTailPair (M := M) z y ∧ h z) ↔ h x := by
  refine ⟨?_,fun a => ⟨x,xf,xy,a⟩⟩
  rintro ⟨z,zf,zy,v⟩
  exact gh_tail_eq Z hw zf yf xf zy xy ▸ v

include real ad dc th in
set_option maxHeartbeats 1600000 in
theorem gh_pc_and (a : GhPointclass Z w R θ h) (b : GhPointclass Z w R θ k) :
    GhPointclass Z w R θ (fun x => h x ∧ k x) := by
  have hw := real.1
  obtain ⟨I,index⟩ := ZF.fseq_space_exists_l J Z hw w
  obtain ⟨d,zero,dw⟩ := hw.1.1
  obtain ⟨i,suc,iw⟩ := hw.1.2 d dw
  obtain ⟨B,C,_,_,g⟩ := gh_tail_graphs Z hw index
  have read x y (xf : Fn0_d w w x) (yf : Fn0_d w w y) := gh_tail_guards Z hw index g xf yf
  have branch := gh_pc_switch Z real ad dc th index zero dw
    (gh_pc_project Z real ad dc th (fun y x yf xf => (read x y xf yf).2) a)
    (gh_pc_project Z real ad dc th (fun y x yf xf => (read x y xf yf).2) b)
  have bad := gh_pc_project Z real ad dc th (fun x y xf yf => (read x y xf yf).1) branch
  apply gh_pc_congr Z (gh_pc_not Z real ad dc th bad)
  intro x xf
  constructor
  · intro none
    constructor
    · apply Classical.byContradiction
      intro no
      obtain ⟨y,yf,xy,hit⟩ := gh_cons Z hw xf zero dw dw
      exact none ⟨y,yf,xy,
        fun _ h => no ((gh_pc_drop Z hw xf yf xy).mp h),fun k => (k hit).elim⟩
    · apply Classical.byContradiction
      intro no
      obtain ⟨y,yf,xy,di⟩ := gh_cons Z hw xf zero dw iw
      have miss (hit : Rd_entry_d d d y) : False := by
        have eq := (fn0_function_l K yf).1.2 _ _ _ di hit
        exact zero d (eq ▸ suc.predecessor_mem)
      exact none ⟨y,yf,xy,
        fun k => (miss k).elim,fun _ h => no ((gh_pc_drop Z hw xf yf xy).mp h)⟩
  · rintro ⟨yes,yes'⟩ ⟨y,yf,guard,left,right⟩
    have xy := guard
    by_cases hit : Rd_entry_d d d y
    · exact left hit ⟨x,xf,xy,yes⟩
    · exact right hit ⟨x,xf,xy,yes'⟩

#print axioms gh_pc_switch
#print axioms gh_pc_drop
#print axioms gh_pc_and
end UltimateL.Intro.RankMarker
