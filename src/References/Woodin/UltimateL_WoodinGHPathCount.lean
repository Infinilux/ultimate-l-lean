import UltimateL_WoodinGHPathUnion

/-! A countable range of a closed OD path system with locally
separated outputs consists entirely of OD elements. This uses DC in
the source model and does not require its omega to be standard. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax

variable {w A F n m p t f g x y h i j T : M.Domain} (hw : M.IsOmega w)

variable (type : ∀ f x, Rd_entry_d (M:=M) f x F → Fn0_d w A f)
    (pool : ∀ p, M.mem p T ↔ (∃ n, M.mem n w ∧ Fn0_d n A p) ∧ GhLivePath (M:=M) F p)
variable (ha : Hod_d A) (od : Od_d F) (sep : GhPathSeparates (M:=M) w F)

variable (uniq : ∀ x y i, Rd_entry_d (M:=M) x i h → Rd_entry_d y i h → x = y)
variable {Q : M.Domain} (dc : Dc_d J w)

variable (steps : GhPathSteps (M:=M) w A F h Q)
    (fn : M.IsSetFunctionFromTo J Q w T) (inc : Cc_increasing_d J Q)

include hw type pool steps fn in
theorem gh_path_limit (ff : Fn0_d w A f) (un : Cc_union_d J Q f)
    (closed : GhPathLimit (M:=M) w A F) : ∃ x, Rd_entry_d f x F := by
  apply closed f ff
  intro i iw
  obtain ⟨j,p,n,jp,ii,pf⟩ := gh_path_stage Z hw pool steps fn iw
  obtain ⟨⟨m,mw,mf⟩,x,_,g,pg,gx⟩ := (pool p).mp (fn.output_mem_of_pairMember jp)
  have nf := Fn0_d.domain_eq_l Z.1 pf mf
  subst m
  have ps : M.MemberSubset p f := fun d dp => (un d).mpr ⟨j,p,jp,dp⟩
  exact ⟨g,x,gx,gh_near_down (((hw.isOrdinal K).mem mw).transitive.memberSubset ii)
    (gh_path_near Z pf ff (type g x gx) ps pg)⟩

include hw pool steps fn in
theorem gh_path_missed (un : Cc_union_d J Q f) (iw : M.mem i w) (xi : Rd_entry_d x i h)
    (fx : Rd_entry_d f x F) : False := by
  obtain ⟨j,p,n,jp,ii,pf⟩ := gh_path_stage Z hw pool steps fn iw
  obtain ⟨k,sj,kw⟩ := hw.1.2 j (fn.input_mem_of_pairMember jp)
  obtain ⟨t,_,kt⟩ := fn.2.2 k kw
  obtain ⟨_,m,_,mf,_,avoid⟩ := steps j k p t sj jp kt
  have eq := Fn0_d.domain_eq_l Z.1 pf mf
  subst m
  exact avoid x i ii xi ⟨f,fun d dt => (un d).mpr ⟨k,t,kt,dt⟩,fx⟩

include hw dc type ha od sep in
set_option maxHeartbeats 1700000 in
theorem gh_path_count (closed : GhPathLimit (M:=M) w A F)
    {D : M.Domain} (sub : ∀ g y, Rd_entry_d (M:=M) g y F → M.mem y D)
    (small : M.CardinalLessOrEqual J D w) (fx : Rd_entry_d f x F) :
    Od_d x := by
  apply Classical.byContradiction
  intro non
  obtain ⟨e,_,ew⟩ := hw.1.1
  obtain ⟨p,pf,ps⟩ := gh_path_restrict Z hw ew (type f x fx)
  obtain ⟨S,words⟩ := ZF.fseq_space_exists_l J Z hw A
  obtainₛ T,cut := ⟪q ∈ S | GhLivePath(F,q)⟫
  have live q : M.mem q T ↔ (∃ n, M.mem n w ∧ Fn0_d n A q) ∧ GhLivePath (M:=M) F q := by
    refine (cut q).trans (and_congr ((words q).trans ?_) Iff.rfl)
    exact ⟨fun ⟨n,nw,h⟩ => ⟨n,nw,fn0_of_function_l K h⟩,
      fun ⟨n,nw,h⟩ => ⟨n,nw,fn0_function_l K h⟩⟩
  have pt := (live p).mpr ⟨⟨e,ew,pf⟩,x,non,f,ps,fx⟩
  obtain ⟨a,inj⟩ := small
  obtain ⟨L,map,up,next⟩ := gh_path_steps Z hw type live ha od sep (h:=a) inj.2 dc pt
  obtain ⟨g,gf,un⟩ := gh_path_union Z hw live next map up
  obtain ⟨y,gy⟩ := gh_path_limit Z hw type live next map gf un closed
  obtain ⟨i,iw,yi⟩ := inj.1.2.2 y (sub _ _ gy)
  exact gh_path_missed Z hw live next map un iw yi gy

#print axioms gh_path_limit
#print axioms gh_path_missed
#print axioms gh_path_count
end UltimateL.Intro.RankMarker
