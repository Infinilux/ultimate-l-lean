import UltimateL_WoodinGHJointSegment

/-! Produce the larger carrier, the separation of real sets and
the minimum hits simultaneously. No containment between the two
seed models is needed as an input. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

local_alias "P₀" => ZF.models_kpi_l Z
variable {w R κ A S U Y α X B D F V i T C E q x : M.Domain}
    (real : Baire_d J w R) (wk : M.mem w κ) (reg : M.IsRegularCardinal J κ)
    (ar : M.MemberSubset A R) (seed : Seed (M:=M) A R S)
    (ju : Ja_d (M:=M) S κ U) (ty : M.TransitiveSet Y) (uy : M.MemberSubset U Y)

variable {θ γ δ H L G : M.Domain} (th : Theta J R θ)
    (br : M.MemberSubset B R) (st : Seed (M:=M) B R T) (all : ∀ y, La_d T y)

include real th ar seed ju in
theorem gh_set_outside_cut (kt : M.mem κ θ) :
    ∃ H, M.MemberSubset H R ∧ ¬ M.mem H U := by
  obtain ⟨G,fn,onto⟩ := ja_below_theta_surjected_by_reals Z real th kt ar seed ju
  obtainₛ H,law := ⟪r ∈ R | ∃ y ∈ U, rd_entry0_sat_l(r,y,G) ∧ r ∉ y⟫
  refine ⟨H,fun r rh => ((law r).mp rh).1,fun hu => ?_⟩
  obtain ⟨r,rr,rh⟩ := onto H hu
  have miss : ¬ M.mem r H := by
    intro inH
    obtain ⟨_,y,_,ry,no⟩ := (law r).mp inH
    exact no ((fn.1.2 r H y rh ry) ▸ inH)
  exact miss ((law r).mpr ⟨rr,H,hu,rh,miss⟩)

def GhJointHit (w R θ U T Y : M.Domain) : Prop :=
  M.mem U Y ∧ M.mem R Y ∧ M.mem w Y ∧ M.TransitiveSet Y ∧ Rd_closed_d Y ∧
    (∃ β, M.mem β θ ∧ M.IsLimitOrdinal β ∧ Ja_d (M:=M) T β Y) ∧
    (∃ st : M.mem T Y, GhReadyAt (M:=M) T Y st) ∧
    (∃ H, M.MemberSubset H R ∧ M.mem H Y ∧ ¬ M.mem H U) ∧
    ∀ x, M.mem x R → (Od_d x ↔ ∃ q α X E, GhMinimumHit Z Y w x q α X E)

include real th ar seed ju br st all in
theorem gh_joint_hit_exists (kt : M.mem κ θ) :
    ∃ Y, GhJointHit Z w R θ U T Y := by
  obtain ⟨H,hr,hu⟩ := gh_set_outside_cut Z real ar seed ju th kt
  obtain ⟨L,⟨tl,G,fn,onto⟩,ul,stl,hl,rl⟩ :=
    gh_joint_seed_segment Z real ar seed ju th br st kt hr
  obtain ⟨β,Y,_,bt,lim,jy,ty,ly,_,_,ready,read⟩ :=
    gh_ready_uniform_root_above_segment Z real th br st all tl stl fn onto
  have ry := plain_jensen_limit_rud Z lim jy
  obtain ⟨_,_,wy,_⟩ := gh_rud_closed_real_core Z real ry (ly R rl)
  refine ⟨Y,ly U ul,ly R rl,wy,ty,ry,⟨β,bt,lim,jy⟩,ready,⟨H,hr,ly H hl,hu⟩,
    fun x xr => ?_⟩
  rw [← read x (tl R rl x xr)]
  refine ⟨gh_minimum_hit_exists Z real ty ry wy,?_⟩
  rintro ⟨q,α,X,E,frame,_⟩
  exact (gh_fixed_hit_exists Z ty ry real.1 wy).mpr
    ⟨q,(gh_cut_frames Z ty ry real.1 wy).mpr ⟨α,X,E,frame⟩⟩

variable {I f g : M.Domain} (ok : M.IsOrdinal κ)
    (early : ∀ i, M.mem i κ → GhUnionClosed Z w R θ i) (bad : ¬ GhUnionClosed Z w R θ κ)

variable (pres : GhPresented Z w R θ A)

include ar seed ju ok early bad pres in
theorem gh_joint_minimum_at_exit (gap : GhIndexedGap Z w R θ I x f g) :
    ∃ B T Y q α X E, M.MemberSubset B R ∧ Seed (M:=M) B R T ∧
      GhJointHit Z w R θ U T Y ∧ M.MemberSubset U Y ∧
      GhMinimumHit Z Y w x q α X E ∧
      ((∃ p β W L, GhCutFrame Z Y w p x β W L ∧ M.mem W U) ↔ M.mem X U) ∧
      (M.mem X U → M.SuccessorOf α w ∧ M.mem q κ ∧ ¬ M.mem E U) := by
  obtain ⟨B,T,br,st,all⟩ := gap.generator
  have kt := (gh_exit_package Z gap.real gap.ad gap.dc gap.theta ok early bad).2.1
  obtain ⟨Y,joint⟩ := gh_joint_hit_exists Z gap.real ar seed ju gap.theta br st all kt
  have save := joint
  obtain ⟨uY,_,_,tr,rd,_,_,⟨H,hr,hy,hu⟩,read⟩ := joint
  obtain ⟨q,α,X,E,hit⟩ := (read x gap.xr).mp gap.od
  have tu := ja_transitive_l S P₀ seed.transitive ju.2
  have reg := gh_exit_regular Z gap.real gap.ad gap.dc gap.theta ok early bad
  have wk := gh_exit_uncountable Z gap.real gap.ad gap.dc gap.theta ok bad
  refine ⟨B,T,Y,q,α,X,E,br,st,save,
    tr U uY,hit,gh_minimum_hit_iff_low Z tr hit tu,fun xu => ?_⟩
  have succ := gh_low_hit_forces_omega_successor Z gap.real tr rd hit.1 gap.xr hr hy hu tu xu
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,rank,_⟩ := hit.1
  have ak := (gh_cut_rank_down Z gap.real wk reg ar seed ju tr (tr U uY) rank xu).1
  refine ⟨succ,(gh_hit_code_iff_height Z gap.real wk reg seed ju tr hit.1).mpr ak,fun eu => ?_⟩
  exact gap.miss (gh_cut_frame_exit Z gap.real ar seed ju gap.ad gap.dc gap.theta gap.idx ok
    early bad pres gap.xr tr (tr U uY) hit.1 xu eu)

#print axioms gh_set_outside_cut
#print axioms gh_joint_hit_exists
#print axioms gh_joint_minimum_at_exit
end UltimateL.Intro.RankMarker
