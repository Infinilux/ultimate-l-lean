import UltimateL_WoodinGHHighRankFootprint

/-! A real first appears at omega plus one. A larger relative
rank already contains every set of reals of the carrier, even when
its height is a successor or has countable cofinality. -/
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

variable {p b t H β W : M.Domain} (ry : Rd_closed_d Y) (wy : M.mem w Y)
    (frame : GhCutFrame Z Y w q x α X E)

variable (xy : M.mem X Y) (rank : Vr_d Y α X) (xr : M.mem x R)
    (hr : M.MemberSubset H R) (hy : M.mem H Y) (hu : ¬ M.mem H U)
    (tu : M.TransitiveSet U)

include real ty ry xy rank xr in
theorem gh_real_rank_above_omega (xx : M.mem x X) : M.mem w α := by
  obtain ⟨D,F,dy,fy,cert⟩ := rank
  obtain ⟨i,_,V,_,iv,xv⟩ := ((cert x (ty X xy x xx)).2.2.2).mp xx
  obtain ⟨vx,rv⟩ := gh_rank_history_value Z ty ry xy dy fy cert iv
  have vy := ty X xy V vx
  have ia := ((cert X xy).2.1.bound_l iv).1
  rcases KP.ordinal_trichotomy_l K (real.1.isOrdinal K) (rv.ordinal_l vy) with eq|wi|iw
  · exact eq ▸ ia
  · exact (cert X xy).1.transitive i ia w wi
  obtain ⟨j,_,p,pair,px⟩ := ((real.2 x).mp xr).2.2 i iw
  obtain ⟨s,t,_,right,both⟩ := pair
  have tv := rv.transitive_l ty vy p (xv p px) t ((both t).mpr (.inr rfl))
  have inside := rv.transitive_l ty vy t tv i ((right i).mpr (.inl rfl))
  exact (KP.mem_irrefl_d K i (rv.ordinal_height_l Z ty vy ((real.1.isOrdinal K).mem iw) inside)).elim

include real ty ry xy rank hr hy in
theorem gh_real_sets_above_omega_successor (wb : M.mem w β) (ba : M.mem β α) : M.mem H X := by
  obtain ⟨D,F,dy,fy,cert⟩ := rank
  obtain ⟨oa,fn,_⟩ := cert X xy
  have wa := oa.transitive β ba w wb
  obtain ⟨V,vd,wv⟩ := fn.2.1 w wa
  obtain ⟨W,wd,bw⟩ := fn.2.1 β ba
  have vy := ty D dy V vd
  have rv := (gh_rank_history_value Z ty ry xy dy fy cert wv).2
  have nums := rv.ordinal_subset_l Z ty vy
  apply ((cert H hy).2.2.2).mpr
  refine ⟨β,ba,W,wd,bw,fun y yh => ?_⟩
  have yy := ty H hy y yh
  apply ((cert y yy).2.2.1 β ba W wd bw).mpr
  refine ⟨w,wb,V,vd,wv,fun p py => ?_⟩
  obtain ⟨i,iw,j,jw,pair⟩ := (fn0_of_function_l K ((real.2 y).mp (hr y yh))).1 p py
  exact rv.kpair_mem_l Z ty vy (real.1.isLimitOrdinal K) (nums i iw) (nums j jw) (ty y yy p py) pair

include real ty ry frame xr hr hy hu tu in
theorem gh_low_hit_forces_omega_successor (xu : M.mem X U) :
    M.SuccessorOf α w := by
  obtain ⟨_,_,_,_,_,_,_,_,xy,_,_,_,_,_,rank,_,_,_,_,_,loc,_⟩ := frame
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,xx,_⟩ := loc
  have wa := gh_real_rank_above_omega Z real ty ry xy rank xr xx
  have oa := rank.ordinal_l xy
  intro i
  constructor
  · intro ia
    rcases KP.ordinal_trichotomy_l K (oa.mem ia) (real.1.isOrdinal K) with eq|iw|wi
    · exact .inr (eq ▸ fun _ => Iff.rfl)
    · exact .inl iw
    exact (hu (tu X xu H (gh_real_sets_above_omega_successor Z real ty ry xy rank hr hy wi ia))).elim
  rintro (iw|eq)
  · exact oa.transitive w wa i iw
  exact (Z.1.eq_of_same_members i w eq) ▸ wa

variable {θ f g I : M.Domain}
    (ok : M.IsOrdinal κ) (early : ∀ i, M.mem i κ → GhUnionClosed Z w R θ i)
    (bad : ¬ GhUnionClosed Z w R θ κ) (pres : GhPresented Z w R θ A)

include ar seed ju frame ok early bad pres in
theorem gh_low_hit_without_coincidence
    (gap : GhIndexedGap Z w R θ I x f g) (orig : GhOriginalSeed (M:=M) R x B T Y)
    (no : ¬ GhExitModelCoincidence Z w R θ x f g) (xu : M.mem X U) :
    M.SuccessorOf α w := by
  have np : ¬ GhPresented Z w R θ B :=
    fun bp => no (gh_presented_original_coincidence Z ok bad gap orig bp)
  have bu : ¬ M.mem B U := by
    intro inside
    have lim := (gh_exit_regular Z gap.real gap.ad gap.dc gap.theta ok early bad).isLimitOrdinal
    obtain ⟨b,bk,L,jl,bl⟩ := (ja_limit_l S P₀ lim ju.2 B).mp inside
    have native := gh_presented_jensen_below_first_exit Z gap.real gap.ad gap.dc gap.theta
      gap.idx ok early bad ar seed pres bk ⟨ok.mem bk,jl⟩
    exact np (gh_native_carrier_real_section_presented Z gap.real gap.ad gap.dc gap.theta gap.idx
      native bl orig.1)
  have by' := orig.members.1
  obtain ⟨br,_,tr,_,⟨_,lim,lev,_⟩,_⟩ := orig
  exact gh_low_hit_forces_omega_successor Z gap.real tr (plain_jensen_limit_rud Z lim lev)
    frame gap.xr br by' bu (ja_transitive_l S P₀ seed.transitive ju.2) xu

#print axioms gh_real_rank_above_omega
#print axioms gh_real_sets_above_omega_successor
#print axioms gh_low_hit_forces_omega_successor
#print axioms gh_low_hit_without_coincidence
end UltimateL.Intro.RankMarker
