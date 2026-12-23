import UltimateL_WoodinGHRankFromCover

/-! At a limit below the regular cut, individual membership of the
elements suffices. A bound on the history is obtained by regularity,
without selecting a presentation or enumerating the elements of X. -/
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

include reg seed ju in
theorem gh_short_history_bound (ak : M.mem α κ)
    (fn : Fn0_d α X F) (all : ∀ i V, Rd_entry_d i V F → M.mem V U) :
    ∃ B, M.mem B U ∧ ∀ i V, Rd_entry_d i V F → M.MemberSubset V B := by
  obtainₛ G,_rel,graph := ⟪i,j ∈ κ | ∃ V ∈ X, rd_entry0_sat_l(i,V,F) ∧
    ∃ W, Relative.ja_value_sat_l(S,j,W) ∧ V ∈ W⟫ using J
  have total i (ia : M.mem i α) : ∃ j, M.mem j κ ∧ Rd_entry_d i j G := by
    obtain ⟨V,vx,iv⟩ := fn.2.1 i ia
    obtain ⟨j,jk,W,jw,vw⟩ := (ja_limit_l S P₀ reg.isLimitOrdinal ju.2 V).mp (all i V iv)
    exact ⟨j,jk,(graph i j).mpr ⟨reg.isCardinal.1.transitive _ ak i ia,jk,V,vx,iv,W,jw,vw⟩⟩
  obtain ⟨z,zk,bound⟩ := gh_club_short_choice Z reg ak total
  obtain ⟨B,jb⟩ := ja_value_exists_l S P₀ z
  refine ⟨B,ja_mem_l S P₀ zk jb ju.2,fun i V iv => ?_⟩
  obtain ⟨j,jz,ij⟩ := bound i (fn.bound_l iv).1
  obtain ⟨_,_,W,_,iw,L,jl,wl⟩ := (graph i j).mp ij
  have eq := (fn0_function_l K fn).1.2 i V W iv iw
  subst W
  exact ja_transitive_l S P₀ seed.transitive jb V
    (ja_mono_l S P₀ ((reg.isCardinal.1.mem zk).transitive.memberSubset jz) jl jb V wl)

include real wk reg ar seed ju ty uy in
theorem gh_limit_rank_at_cut (xy : M.mem X Y) (rank : Vr_d Y α X)
    (lim : M.IsLimitOrdinal α) (ak : M.mem α κ) (sub : M.MemberSubset X U) : M.mem X U := by
  obtain ⟨D,F,dy,fy,cert⟩ := rank
  have fn := gh_cut_range ty xy dy cert
  obtain ⟨B,bu,bound⟩ := gh_short_history_bound Z reg seed ju ak fn
    (fun _ V iv => sub V (fn.bound_l iv).2)
  apply (gh_rank_from_cover Z real wk reg ar seed ju ty uy xy ⟨D,F,dy,fy,cert⟩ bu ?_).2
  intro t tx
  obtain ⟨i,ia,V,vd,iv,tv⟩ := ((cert t (ty X xy t tx)).2.2.2).mp tx
  obtain ⟨j,ja,ij⟩ := lim.2.2 i ia
  obtain ⟨W,wd,jw⟩ := (cert X xy).2.1.2.1 j ja
  exact bound j W jw t (((cert t (ty X xy t tx)).2.2.1 j ja W wd jw).mpr ⟨i,ij,V,vd,iv,tv⟩)

include real wk reg ar seed ju ty uy in
theorem gh_limit_rank_at_cut_iff (xy : M.mem X Y) (rank : Vr_d Y α X)
    (lim : M.IsLimitOrdinal α) :
    M.mem X U ↔ M.mem α κ ∧ M.MemberSubset X U :=
  ⟨fun xu => ⟨(gh_cut_rank_down Z real wk reg ar seed ju ty uy rank xu).1,
    ja_transitive_l S P₀ seed.transitive ju.2 X xu⟩,
   fun h => gh_limit_rank_at_cut Z real wk reg ar seed ju ty uy xy rank lim h.1 h.2⟩

include real wk reg ar seed ju ty uy in
theorem gh_frame_limit_from_members (qk : M.mem q κ) (lim : M.IsLimitOrdinal α)
    (frame : GhCutFrame Z Y w q x α X E) (sub : M.MemberSubset X U) : M.mem X U := by
  obtain ⟨_,_,_,_,_,_,_,_,xy,_,_,_,h,k,rank,_⟩ := frame
  have tk := (gh_cut_keep_pair Z real.1 wk reg seed.transitive ju qk k).1
  have ak := (gh_cut_keep_pair Z real.1 wk reg seed.transitive ju tk h).1
  exact gh_limit_rank_at_cut Z real wk reg ar seed ju ty uy xy rank lim ak sub

#print axioms gh_short_history_bound
#print axioms gh_limit_rank_at_cut
#print axioms gh_limit_rank_at_cut_iff
#print axioms gh_frame_limit_from_members
end UltimateL.Intro.RankMarker
