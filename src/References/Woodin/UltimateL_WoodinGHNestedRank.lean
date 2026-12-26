import UltimateL_WoodinGHNestedReady
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "P₀" => ZF.models_kpi_l Z
variable {S T B C U X Y β b i j s t h k : M.Domain}
variable {D E L A H Q w a d e z κ m n : M.Domain}

/- To change to a seed not in the given level we bound the new
levels in genuine ambient V-ranks. The ordinal budget comes entirely
from the original ready seed. These rank estimates are not used as
native recursion witnesses. -/
set_predicate GhNestedRank / ghNestedRank_m (Q T i β) in M using Z, K, J :=
  ⟪∃ h ∈ β, GhNestedHeight(Q,i,h) ∧ ∃ X V,
    Relative.ja_value_sat_l(T,i,X) ∧ v_sat_l(h,V) ∧ X ⊆ V⟫

variable (lim : M.IsLimitOrdinal β) (tr : M.TransitiveSet S)
    (lev : Ja_d (M:=M) S β U)
    (ord : ∀ i, M.mem i β ↔ M.mem i U ∧ M.IsOrdinal i)
    (cross : LimitCrossValues_d β U)
    (db : M.mem d β) (jq : Relative.Ja_value_d S d Q)
    (base : ∀ k, M.IsLimitOrdinal k → M.mem d k → ∀ V, V_d J k V → M.MemberSubset T V)

include Z lim tr lev ord cross db jq base in
theorem gh_nested_rank_step (ib : M.mem i β) (prev : ∀ j, M.mem j i → GhNestedRank Z Q T j β) :
    GhNestedRank Z Q T i β := by
  have tq := ja_transitive_l S P₀ tr jq
  have tu := ja_transitive_l S P₀ tr lev.2
  obtain ⟨h,hb,height⟩ := gh_nested_height_ready Z tq lim lev tu ord cross
    (ja_mem_l S P₀ db jq lev.2) ib
  have oi := lim.1.mem ib
  have od := lim.1.mem db
  have lh := (gh_nested_height_lim Z tq oi height).1
  have dh := gh_nested_height_base Z tq od (ja_ordinal_subset_l P₀ tr od jq) oi height
  obtain ⟨V,rank⟩ := ZF.v_exists_l J Z lh.1
  obtain ⟨X,jx⟩ := ja_value_exists_l T P₀ i
  refine ⟨h,hb,height,X,V,jx,rank,fun y yx => ?_⟩
  rcases (ja_equation_l T P₀ jx y).mp yx with yt | ⟨j,ji,Y,jy,W,step,yw⟩
  · exact base h lh dh V rank y yt
  obtain ⟨k,_,hk,L,R,jl,rk,sub⟩ := prev j ji
  obtain rfl := ja_value_unique_l T P₀ jl jy
  have kh := gh_nested_height_strict Z tq oi ji hk height
  have lv := v_subset_mem_l J rank (ZF.v_mem_l J Z rk rank kh) sub
  exact gh_club_step_rank Z lh rank lv step y yw

include Z lim tr lev ord cross db base in
theorem gh_nested_rank_below (ib : M.mem i β) (jx : Relative.Ja_value_d T i X) :
    ∃ h, M.mem h β ∧ ∃ V, V_d J h V ∧ M.MemberSubset X V := by
  obtain ⟨Q,jq⟩ := ja_value_exists_l S P₀ d
  have done : GhNestedRank Z Q T i β := by
    obtainₛ D,cut := ⟪a ∈ β | ¬ GhNestedRank(Q,T,a,β)⟫ using J
    apply Classical.byContradiction
    intro no
    obtain ⟨a,ad,first⟩ := KP.mem_minimal_exists_d K ⟨i,(cut i).mpr ⟨ib,no⟩⟩
    obtain ⟨ab,miss⟩ := (cut a).mp ad
    apply miss
    apply gh_nested_rank_step Z lim tr lev ord cross db jq base ab
    intro j ja
    exact Classical.byContradiction fun h => first j ((cut j).mpr ⟨lim.1.transitive a ab j ja,h⟩) ja
  obtain ⟨h,hb,_,Y,V,jy,rank,sub⟩ := done
  obtain rfl := ja_value_unique_l T P₀ jy jx
  exact ⟨h,hb,V,rank,sub⟩

include Z lim tr lev ord cross db base in
theorem gh_nested_rank_total (tt : M.TransitiveSet T) (ib : M.mem i β) :
    ∃ h, M.mem h β ∧ GhNestedHeight (M:=M) T i h := by
  obtain ⟨s,si⟩ := KP.exists_successor K i
  obtain ⟨X,jx⟩ := ja_value_exists_l T P₀ s
  obtain ⟨k,kb,V,rank,sub⟩ := gh_nested_rank_below Z lim tr lev ord cross db base
    (Pmax.Prep.succ_mem_limit_l Z lim ib si) jx
  obtainₛ h,cut := ⟪u ∈ X | KP.ord0_sat_l(u)⟫
  have oh := gh_nested_cut_ord Z (ja_transitive_l T P₀ tt jx) cut
  have hk : M.MemberSubset h k := by
    intro u uh
    obtain ⟨ux,ou⟩ := (cut u).mp uh
    exact ZF.v_ordinal_height_l Z rank ou (sub u ux)
  exact ⟨h,ordinal_down_l K oh lim.1 hk kb,s,X,si,jx,cut⟩

#print axioms gh_nested_rank_step
#print axioms gh_nested_rank_below
#print axioms gh_nested_rank_total
end UltimateL.Intro.RankMarker
