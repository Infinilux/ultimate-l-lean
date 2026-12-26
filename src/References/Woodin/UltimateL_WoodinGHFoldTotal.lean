import UltimateL_WoodinGHFoldExtend

/-! A transitive set whose membership diagram is coded below the cut has
all of its elements in the cut. The argument uses internal foundation twice. -/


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

variable (reg : M.IsRegularCardinal J κ) (st : M.TransitiveSet S)
    (ju : Ja_d (M:=M) S κ U) (mk : M.mem μ κ) (ru : M.mem R U)

variable (tr : M.TransitiveSet T) (code : GhFoldCode (M:=M) T μ E R)

include reg st ju mk ru tr code in
set_option maxHeartbeats 2400000 in
theorem gh_fold_total :
    ∃ Q, M.mem Q U ∧ GhFoldGraph (M:=M) μ R Q ∧
      ∀ x i, Rd_entry_d x i E → Rd_entry_d i x Q := by
  obtain ⟨Q,qu,fold,all⟩ := gh_fold_union Z reg st ju mk ru
  refine ⟨Q,qu,fold,?_⟩
  have mu := ja_ordinal_subset_l P₀ st ju.1 ju.2 μ mk
  have tu := ja_transitive_l S P₀ st ju.2
  obtainₛ D,bad := ⟪t ∈ T | ∃ j, rd_entry0_sat_l(t,j,E) ∧ ¬ rd_entry0_sat_l(j,t,Q)⟫
  intro x i xi
  apply Classical.byContradiction
  intro no
  obtain ⟨y,yd,min⟩ := KP.mem_minimal_exists_d K
    ⟨x,(bad x).mpr ⟨(code.1.bound_l xi).1,i,xi,no⟩⟩
  obtain ⟨yt,k,yk,ne⟩ := (bad y).mp yd
  have km := (code.1.bound_l yk).2
  have below (t) (ty : M.mem t y) (j) (tj : Rd_entry_d t j E) : Rd_entry_d j t Q :=
    Classical.byContradiction fun h => min t ((bad t).mpr ⟨tr y yt t ty,j,tj,h⟩) ty
  obtain ⟨step,law⟩ := gh_fold_next Z tr code fold yk below
  have yu := gh_fold_value Z reg st ju mk ru qu km law
  have found := gh_fold_add Z (plain_jensen_limit_rud Z reg.isLimitOrdinal ju)
    qu (tu μ mu k km) yu fold step
  obtain ⟨z,kz⟩ := all k km found
  exact ne ((gh_fold_exact Z tr code fold yk kz).symm ▸ kz)

include reg st ju mk ru tr code in
theorem gh_fold_subset : M.MemberSubset T U := by
  obtain ⟨Q,qu,_,read⟩ := gh_fold_total Z reg st ju mk ru tr code
  intro x xt
  obtain ⟨i,_,xi⟩ := code.1.2.1 x xt
  exact (rd_entry_transitive_l (ja_transitive_l S P₀ st ju.2) qu (read x i xi)).2

#print axioms gh_fold_total
#print axioms gh_fold_subset
end UltimateL.Intro.RankMarker
