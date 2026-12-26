import UltimateL_WoodinGHFoldTotal
import UltimateL_WoodinGHHfStage
import UltimateL_WoodinGHCountedQuery

/-! Collapse a diagram on internal natural numbers. Every hereditarily
countable object belongs to every such regular Jensen cut. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative

variable {S κ B C T F X Y a b w : M.Domain}
local_alias "P₀" => ZF.models_kpi_l Z

open Pmax
variable {D E H R U V L G P Q Y' o p q t f g h i j k l s u v x y z F' μ : M.Domain}

variable {A : M.Domain}

theorem gh_fold_diagram (hw : M.IsOmega w) (rank : V_d J w V) (cover : Kc_cover_d w T h x) :
    ∃ G, M.MemberSubset G V ∧ GhFoldCode (M:=M) T w h G := by
  obtain ⟨tr,_,fn,inj⟩ := cover
  obtainₛ G,rel,read := ⟪i,j ∈ w | ∃ u ∈ T, ∃ v ∈ u,
    rd_entry0_sat_l(u,j,h) ∧ rd_entry0_sat_l(v,i,h)⟫ using J
  refine ⟨G,?_,fn,?_⟩
  · intro p pg
    obtain ⟨i,j,pair⟩ := rel.1 p pg
    obtain ⟨iw,jw,_⟩ := (read i j).mp ⟨p,pair,pg⟩
    have sub := ZF.v_ordinal_subset_l J Z rank
    exact ZF.v_kpair_mem_l Z (hw.isLimitOrdinal K) rank (sub i iw) (sub j jw) pair
  intro u j uj i
  obtain ⟨ut,jw⟩ := fn.bound_l uj
  refine (read i j).trans ?_
  constructor
  · rintro ⟨_,_,v,vt,t,tv,vj,ti⟩
    obtain rfl := inj u ut v vt j jw uj vj
    exact ⟨t,tv,ti⟩
  rintro ⟨t,tu,ti⟩
  exact ⟨(fn.bound_l ti).2,jw,u,ut,t,tu,uj,ti⟩

variable (real : Baire_d J w R) (wk : M.mem w κ) (reg : M.IsRegularCardinal J κ)
    (seed : Seed (M:=M) A R S) (ju : Ja_d (M:=M) S κ U)

include real wk reg seed ju in
theorem gh_fold_counted (cover : Kc_cover_d w T h x) : M.MemberSubset T U := by
  obtain ⟨V,rank⟩ := ZF.v_exists_l J Z (real.1.isOrdinal K)
  obtain ⟨G,sub,code⟩ := gh_fold_diagram Z real.1 rank cover
  obtain ⟨_,C,_,_,cu,_,_,power⟩ := gh_hf_stage Z real wk reg seed ju rank
  have gu := ja_transitive_l S P₀ seed.transitive ju.2 C cu G (power G sub)
  exact gh_fold_subset Z reg seed.transitive ju wk gu cover.1 code

include real wk reg seed ju in
theorem gh_hc_cut (small : Kh_counted_d w x) : M.mem x U := by
  obtain ⟨T,h,cover⟩ := small
  exact gh_fold_counted Z real wk reg seed ju cover x cover.2.1

#print axioms gh_fold_diagram
#print axioms gh_fold_counted
#print axioms gh_hc_cut
end UltimateL.Intro.RankMarker
