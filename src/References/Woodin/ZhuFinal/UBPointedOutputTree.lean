import UBPointedPwImage
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka
open UltimateL.RouteCol
variable {M N : Structure.{0}} (Z : M.Models ZF) (W : N.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l (ZF.modelsKP W)
local_alias "K0" => ZF.modelsKP W
set_option maxHeartbeats 2000000

set_predicate VpPerfectTree / vpPerfectTree_m (R F T) in M using J :=
  ⟪Tree_d(F,T) ∧ (∃ s,s ∈ T) ∧ ∀ s ∈ T,∃ x ∈ R,∃ y ∈ R,
      branch_sat_l(F,T,x) ∧ branch_sat_l(F,T,y) ∧ s ⊆ x ∧ s ⊆ y ∧ x ≠ y⟫

/-- Produce an actual perfect output tree in the local model. The
ambient branches, including new reals not in that model, really
satisfy the full splitting-path test. -/
theorem vp_output_tree (e : FullMap N M) {w R0 F P U L H a : N.Domain} {R : M.Domain}
    (real : Baire_d J (e.map w) R) (r0 : Baire_d I w R0)
    (space : Fseq_space_d I w w F)
    (np : Npair_d I w P)
    (split : Split_d I w F P U L H) (au : N.mem a U) :
    ∃ T : N.Domain,VpPerfectTree (M:=M) R (e.map F) (e.map T) ∧
      ∀ y,M.mem y R → Branch_d (e.map F) (e.map T) y →
        Pw_d J (e.map w) (e.map P) (e.map U) (e.map L) (e.map H) (e.map a) y := by
  have bs := finite_natural_space_image Z W e r0.1 space
  have np' := vp_npair_image Z W e np
  have split' := vp_split_image Z W e np split
  obtainₛ T,tr := ⟪s ∈ F | ∃ x ∈ R0,pw_sat_l(w,P,U,L,H,a,x) ∧ s ⊆ x⟫ using I
  have bigread {s : M.Domain} (st : M.mem s (e.map T)) :
      ∃ x : N.Domain,N.mem x R0 ∧ Pw_d I w P U L H a x ∧ M.MemberSubset s (e.map x) := by
    obtain ⟨s0,s0t,es⟩ := (e.full T s).mp st
    obtain ⟨_,x,xr,pw,sx⟩ := (tr s0).mp s0t
    exact ⟨x,xr,pw,es ▸ (image_subset_iff_l e.map e.inj e.full).mpr sx⟩
  have bigT : Tree_d (e.map F) (e.map T) := by
    refine ⟨fun s st=>?_ ,fun s st t tf ts=>?_⟩
    · obtain ⟨s0,s0t,es⟩ := (e.full T s).mp st
      exact es ▸ e.mem.mpr ((tr s0).mp s0t).1
    · obtain ⟨s0,s0t,es⟩ := (e.full T s).mp st
      obtain ⟨t0,t0f,et⟩ := (e.full F t).mp tf
      subst s
      subst t
      obtain ⟨_,x,xr,pw,sx⟩ := (tr s0).mp s0t
      exact e.mem.mpr ((tr t0).mpr ⟨t0f,x,xr,pw,fun i it=>sx i ((image_subset_iff_l e.map e.inj e.full).mp ts i it)⟩)
  have in_real {x : N.Domain} (xr : N.mem x R0) : M.mem (e.map x) R :=
    (real.2 _).mpr (image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full ((r0.2 x).mp xr))
  have in_branch {x : N.Domain} (xr : N.mem x R0) (pw : Pw_d I w P U L H a x) :
      Branch_d (e.map F) (e.map T) (e.map x) := by
    intro s sf sx
    obtain ⟨s0,s0f,es⟩ := (e.full F s).mp sf
    subst s
    exact e.mem.mpr ((tr s0).mpr ⟨s0f,x,xr,pw,(image_subset_iff_l e.map e.inj e.full).mp sx⟩)
  obtain ⟨x,xr,xpw⟩ := pw_nonempty_l I W r0 space np split au
  obtain ⟨z,_,zw⟩ := r0.1.1.1
  obtain ⟨s,sf,cut,_⟩ := ds_prefix_l I W r0.1 ((r0.2 x).mp xr) zw
  have st := (tr s).mpr ⟨(space s).mpr ⟨z,zw,sf⟩,x,xr,xpw,(ds_restrict_iff_l I sf ((r0.2 x).mp xr).1).mp cut⟩
  refine ⟨T,⟨bigT,⟨e.map s,e.mem.mpr st⟩,?_⟩,?_⟩
  · intro s st
    obtain ⟨s0,s0t,es⟩ := (e.full T s).mp st
    obtain ⟨s0f,x,xr,pw,sx⟩ := (tr s0).mp s0t
    obtain ⟨y,yr,ypw,sy,ne⟩ := pw_noisolated_l I W r0 space np split au xr pw s0f sx
    exact ⟨e.map x,in_real xr,e.map y,in_real yr,in_branch xr pw,in_branch yr ypw,
      es ▸ (image_subset_iff_l e.map e.inj e.full).mpr sx,
      es ▸ (image_subset_iff_l e.map e.inj e.full).mpr sy,fun eq=>ne (e.inj (Z.1.eq_of_same_members _ _ eq).symm)⟩
  · intro y yr branch
    intro n b nw walk
    apply Classical.byContradiction
    intro bad
    obtain ⟨s,sf,sy,near⟩ := lc_and_l J Z real bs yr
      (walk_local_l J Z real bs np' split' (e.mem.mpr au) n nw b y yr walk)
      (pre_local_l J Z real bs np' (split'.1 b (walk_bound_l J walk)) yr)
    obtain ⟨x,xr,pw,sx⟩ := bigread (branch s sf sy)
    have xp := vp_pw_image Z W e r0.1 np space split au pw
    have q := near (e.map x) (in_real xr) sx
    exact bad (q.2.mp (xp n b nw q.1))

#print axioms vp_output_tree
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
