import UltimateL_WoodinGHWitnessRankPrefixes

/-! Test a prospective ordinal height using only ranks that already
belong to the cut. Neither the top layer nor an enumeration of it
appears in the test. The induction is internal to the given model. -/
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

variable (ry : Rd_closed_d Y) (xy : M.mem X Y) (dy : M.mem D Y) (fy : M.mem F Y)
    (cert : ∀ t, M.mem t Y → Vc_d α X D F t) (ak : M.mem α κ)

def GhPowerTest (Y U α : M.Domain) : Prop :=
  ∀ i, M.mem i α → ∀ V, M.mem V U → Vr_d Y i V → GhRankPowerBound (M:=M) U Y V

include real wk reg ar seed ju ty uy ry xy ak in
set_option maxHeartbeats 2000000 in
theorem gh_rank_from_power_test (rank : Vr_d Y α X) (test : GhPowerTest (M:=M) Y U α) :
    M.mem X U := by
  have oa := rank.ordinal_l xy
  obtain ⟨D,F,dy,fy,cert⟩ := rank
  have fn := (cert X xy).2.1
  have val i V (iv : Rd_entry_d i V F) := gh_rank_history_value Z ty ry xy dy fy cert iv
  have all : ∀ i V, Rd_entry_d i V F → M.mem V U := by
    intro k W kw
    apply Classical.byContradiction
    intro miss
    obtainₛ L,law := ⟪i ∈ α | ∃ V ∈ X, rd_entry0_sat_l(i,V,F) ∧ V ∉ U⟫
    obtain ⟨i,il,min⟩ := KP.mem_minimal_exists_d K
      ⟨k,(law k).mpr ⟨(fn.bound_l kw).1,W,(val k W kw).1,kw,miss⟩⟩
    obtain ⟨ia,V,vx,iv,no⟩ := (law i).mp il
    have vy := ty X xy V vx
    obtain ⟨D',G,dy',gy,step⟩ := (val i V iv).2
    have prev j H (jh : Rd_entry_d j H G) : M.mem H U := by
      have ji := ((step V vy).2.1.bound_l jh).1
      have ja := oa.transitive i ia j ji
      obtain ⟨P,_,jp⟩ := fn.2.1 j ja
      obtain ⟨hv,rh⟩ := gh_rank_history_value Z ty ry vy dy' gy step jh
      obtain ⟨px,rp⟩ := val j P jp
      have eq := rh.unique_l Z ty (ty V vy H hv) (ty X xy P px) rp
      subst P
      exact Classical.byContradiction fun h => min j ((law j).mpr ⟨ja,H,px,jp,h⟩) ji
    apply no
    apply gh_rank_from_earlier_values Z real wk reg ar seed ju ty uy vy dy' gy step
      (reg.isCardinal.1.transitive _ ak _ ia) prev
    intro j H jh _
    exact test j (oa.transitive i ia j ((step V vy).2.1.bound_l jh).1) H (prev j H jh)
      (gh_rank_history_value Z ty ry vy dy' gy step jh).2
  exact gh_rank_from_earlier_values Z real wk reg ar seed ju ty uy xy dy fy cert ak all
    (fun i V iv _ => test i (fn.bound_l iv).1 V (all i V iv) (val i V iv).2)

include real wk reg ar seed ju ty uy ry xy in
theorem gh_rank_iff_power_test (rank : Vr_d Y α X) :
    M.mem X U ↔ M.mem α κ ∧ GhPowerTest (M:=M) Y U α := by
  constructor
  · intro xu
    refine ⟨(gh_cut_rank_down Z real wk reg ar seed ju ty uy rank xu).1,?_⟩
    intro i ia V vu rv
    have vx := (rank.compare_l Z ty xy (uy V vu) rv
      ((rank.ordinal_l xy).transitive.memberSubset ia)).2 ia
    exact ⟨X,xu,fun _ h sub => rank.subset_mem_l ty xy vx h sub⟩
  rintro ⟨h,test⟩
  exact gh_rank_from_power_test Z real wk reg ar seed ju ty uy ry xy h rank test

include real wk reg ar seed ju ty uy ry xy ak in
theorem gh_missing_rank_has_unbounded_power (rank : Vr_d Y α X) (miss : ¬ M.mem X U) :
    ∃ i V, M.mem i α ∧ M.mem V U ∧ Vr_d Y i V ∧
      ∀ b T, M.mem b κ → Ja_d (M:=M) S b T →
        ∃ t, M.mem t Y ∧ M.MemberSubset t V ∧ ¬ M.mem t T := by
  apply Classical.byContradiction
  intro no
  apply miss
  apply gh_rank_from_power_test Z real wk reg ar seed ju ty uy ry xy ak rank
  intro i ia V vu rv
  apply Classical.byContradiction
  intro fail
  apply no
  refine ⟨i,V,ia,vu,rv,fun b T bk jt => ?_⟩
  apply Classical.byContradiction
  intro all
  exact fail ⟨T,ja_mem_l S P₀ bk jt.2 ju.2,fun t h sub =>
    Classical.byContradiction fun outside => all ⟨t,h,sub,outside⟩⟩

include real wk reg ar seed ju ty uy ry in
theorem gh_frame_rank_from_power_test (frame : GhCutFrame Z Y w q x α X E)
    (qk : M.mem q κ) (test : GhPowerTest (M:=M) Y U α) : M.mem X U := by
  obtain ⟨_,_,_,_,_,_,_,_,xy,_,_,_,h,k,rank,_⟩ := frame
  have tk := (gh_cut_keep_pair Z real.1 wk reg seed.transitive ju qk k).1
  have ak := (gh_cut_keep_pair Z real.1 wk reg seed.transitive ju tk h).1
  exact gh_rank_from_power_test Z real wk reg ar seed ju ty uy ry xy ak rank test

#print axioms gh_rank_from_power_test
#print axioms gh_rank_iff_power_test
#print axioms gh_missing_rank_has_unbounded_power
#print axioms gh_frame_rank_from_power_test
end UltimateL.Intro.RankMarker
