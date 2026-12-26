import UltimateL_WoodinGHLowLimitRank

/-! Any earlier value of the actual rank history has its own relative
rank certificate. Below the cut only the successor steps need covers. -/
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

include Z ty ry xy dy fy cert in
theorem gh_rank_history_value (iv : Rd_entry_d i V F) :
    M.mem V X ∧ Vr_d Y i V := by
  have rank : Vr_d Y α X := ⟨D,F,dy,fy,cert⟩
  obtain ⟨oa,fn,_⟩ := cert X xy
  obtain ⟨ia,vd⟩ := fn.bound_l iv
  have vx := (gh_cut_range ty xy dy cert).bound_l iv
  have iy := ty X xy i (rank.ordinal_subset_l Z ty xy i ia)
  obtain ⟨G,res⟩ := ZF.exists_restriction Z J F i
  have gy := gh_restriction_stays Z fy iy res ry
  have gn := fn0_of_function_l K (res.isSetFunctionFromTo (fn0_function_l K fn)
    (oa.transitive.memberSubset ia))
  have move {j W t} (ji : M.MemberSubset j i) (h : Vc_step_d j D F W t) :
      Vc_step_d j D G W t := by
    refine h.trans ⟨?_,?_⟩
    · rintro ⟨l,lj,L,ld,ll,sub⟩
      exact ⟨l,lj,L,ld,(res.2 l L).mpr ⟨ji l lj,ll⟩,sub⟩
    rintro ⟨l,lj,L,ld,ll,sub⟩
    exact ⟨l,lj,L,ld,((res.2 l L).mp ll).2,sub⟩
  refine ⟨vx.2,D,G,dy,gy,fun t h => ⟨oa.mem ia,gn,?_,
    move (fun _ => id) ((cert t h).2.2.1 i ia V vd iv)⟩⟩
  intro j ji W wd jw
  exact move ((oa.mem ia).transitive.memberSubset ji)
    ((cert t h).2.2.1 j (oa.transitive i ia j ji) W wd ((res.2 j W).mp jw).2)

def GhRankPowerBound (U Y V : M.Domain) : Prop :=
  ∃ B, M.mem B U ∧ ∀ t, M.mem t Y → M.MemberSubset t V → M.mem t B

include real wk reg ar seed ju ty uy xy dy fy cert ak in
theorem gh_rank_from_earlier_values
    (old : ∀ i V, Rd_entry_d i V F → M.mem V U)
    (last : ∀ i V, Rd_entry_d i V F → (∀ j, M.mem j α → ¬ M.mem i j) →
      GhRankPowerBound (M:=M) U Y V) : M.mem X U := by
  have rank : Vr_d Y α X := ⟨D,F,dy,fy,cert⟩
  have fn := (cert X xy).2.1
  by_cases grow : ∀ i, M.mem i α → ∃ j, M.mem j α ∧ M.mem i j
  · obtain ⟨B,bu,bound⟩ := gh_short_history_bound Z reg seed ju ak (gh_cut_range ty xy dy cert) old
    apply (gh_rank_from_cover Z real wk reg ar seed ju ty uy xy rank bu ?_).2
    intro t tx
    obtain ⟨i,ia,V,vd,iv,tv⟩ := ((cert t (ty X xy t tx)).2.2.2).mp tx
    obtain ⟨j,ja,ij⟩ := grow i ia
    obtain ⟨W,wd,jw⟩ := fn.2.1 j ja
    exact bound j W jw t (((cert t (ty X xy t tx)).2.2.1 j ja W wd jw).mpr ⟨i,ij,V,vd,iv,tv⟩)
  obtain ⟨i,no⟩ := Classical.not_forall.mp grow
  obtain ⟨ia,maximal⟩ := Classical.not_imp.mp no
  obtain ⟨V,vd,iv⟩ := fn.2.1 i ia
  obtain ⟨B,bu,cover⟩ := last i V iv (fun j ja ij => maximal ⟨j,ja,ij⟩)
  apply (gh_rank_from_cover Z real wk reg ar seed ju ty uy xy rank bu ?_).2
  intro t tx
  have yt := ty X xy t tx
  apply cover t yt
  obtain ⟨j,ja,W,wd,jw,tw⟩ := ((cert t yt).2.2.2).mp tx
  have oa := rank.ordinal_l xy
  rcases KP.ordinal_trichotomy_l K (oa.mem ja) (oa.mem ia) with eq|lt|gt
  · subst j
    exact (fn0_function_l K fn).1.2 i W V jw iv ▸ tw
  · intro y h
    have yw := tw y h
    obtain ⟨l,lj,L,ld,ll,sub⟩ := ((cert y (ty t yt y h)).2.2.1 j ja W wd jw).mp yw
    exact ((cert y (ty t yt y h)).2.2.1 i ia V vd iv).mpr
      ⟨l,(oa.mem ia).transitive _ lt _ lj,L,ld,ll,sub⟩
  exact (maximal ⟨j,ja,gt⟩).elim

#print axioms gh_rank_history_value
#print axioms gh_rank_from_earlier_values
end UltimateL.Intro.RankMarker
