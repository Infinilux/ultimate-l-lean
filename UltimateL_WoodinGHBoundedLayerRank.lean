import UltimateL_WoodinGHBoundedLayerLadder

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge
open InnerModel.Relative

variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

local_alias "P₀" => ZF.models_kpi_l Z
variable {S T B C U X Y β b i j s t h k : M.Domain}
variable {D E L A H Q R V w a d e z κ m n : M.Domain}

set_predicate GhLayerLow / ghLayerLow_m (w d T i β) in M using Z, J :=
  ⟪∃ h ∈ β, GhLayerLadder(w,d,i,h) ∧ ∃ X V,
    Relative.ja_value_sat_l(T,i,X) ∧ v_sat_l(h,V) ∧ X ⊆ V⟫

variable (lim : M.IsLimitOrdinal β) (hw : M.IsOmega w) (arith : GhLayerArithmetic Z w β)
    (db : M.mem d β)
    (base : ∀ k, M.IsLimitOrdinal k → M.mem d k → ∀ V, V_d J k V → M.MemberSubset T V)

include Z lim hw arith db base in
theorem gh_layer_low_step (ib : M.mem i β) (old : ∀ j, M.mem j i → GhLayerLow Z w d T j β) :
    GhLayerLow Z w d T i β := by
  obtain ⟨h,hb,lad,lh,dh⟩ := gh_layer_ladder_total Z lim hw arith db ib
  obtain ⟨V,rank⟩ := ZF.v_exists_l J Z lh.1
  obtain ⟨X,jx⟩ := ja_value_exists_l T P₀ i
  refine ⟨h,hb,lad,X,V,jx,rank,fun y yx => ?_⟩
  rcases (ja_equation_l T P₀ jx y).mp yx with yt|⟨j,ji,Y,jy,W,step,yw⟩
  · exact base h lh dh V rank y yt
  obtain ⟨k,_,small,L,D,jl,rk,sub⟩ := old j ji
  obtain rfl := ja_value_unique_l T P₀ jl jy
  have kh := gh_layer_ladder_strict Z hw (lim.1.mem db) (lim.1.mem ib) ji small lad
  have lv := v_subset_mem_l J rank (ZF.v_mem_l J Z rk rank kh) sub
  exact gh_club_step_rank Z lh rank lv step y yw

include Z lim hw arith db base in
theorem gh_layer_low (ib : M.mem i β) (jx : Relative.Ja_value_d T i X) :
    ∃ h, M.mem h β ∧ ∃ V, V_d J h V ∧ M.MemberSubset X V := by
  have done : GhLayerLow Z w d T i β := by
    obtainₛ D,cut := ⟪a ∈ β | ¬ GhLayerLow(w,d,T,a,β)⟫ using J
    apply Classical.byContradiction
    intro no
    obtain ⟨a,ad,first⟩ := KP.mem_minimal_exists_d K ⟨i,(cut i).mpr ⟨ib,no⟩⟩
    obtain ⟨ab,miss⟩ := (cut a).mp ad
    apply miss
    apply gh_layer_low_step Z lim hw arith db base ab
    intro j ja
    exact Classical.byContradiction fun h => first j ((cut j).mpr ⟨lim.1.transitive a ab j ja,h⟩) ja
  obtain ⟨h,hb,_,Y,V,jy,rank,sub⟩ := done
  obtain rfl := ja_value_unique_l T P₀ jy jx
  exact ⟨h,hb,V,rank,sub⟩

/- Height bound before any native cross-seed closure has been obtained. -/
include Z lim hw arith db base in
theorem gh_layer_height (tt : M.TransitiveSet T) (ib : M.mem i β) :
    ∃ h, M.mem h β ∧ GhNestedHeight (M:=M) T i h := by
  obtain ⟨s,si⟩ := KP.exists_successor K i
  obtain ⟨X,jx⟩ := ja_value_exists_l T P₀ s
  obtain ⟨k,kb,V,rank,sub⟩ := gh_layer_low Z lim hw arith db base
    (Pmax.Prep.succ_mem_limit_l Z lim ib si) jx
  obtainₛ h,cut := ⟪u ∈ X | KP.ord0_sat_l(u)⟫
  have oh := gh_nested_cut_ord Z (ja_transitive_l T P₀ tt jx) cut
  have hk : M.MemberSubset h k := by
    intro u uh
    obtain ⟨ux,ou⟩ := (cut u).mp uh
    exact ZF.v_ordinal_height_l Z rank ou (sub u ux)
  exact ⟨h,ordinal_down_l K oh lim.1 hk kb,s,X,si,jx,cut⟩

#print axioms gh_layer_low_step
#print axioms gh_layer_low
#print axioms gh_layer_height
end UltimateL.Intro.RankMarker
