import UltimateL_WoodinGHClubReady

/-! The uncountable regular endpoint itself passes the native test. Every
ordinal included in a member of the endpoint is strictly below the cut. -/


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

variable {A R : M.Domain} (real : Baire_d J w R) (wk : M.mem w κ)
    (reg : M.IsRegularCardinal J κ) (ar : M.MemberSubset A R) (seed : Seed (M := M) A R S)


variable {U : M.Domain} (ju : Ja_d (M:=M) S κ U)

include real wk reg ar seed ju in
theorem gh_cut_ready :
    M.TransitiveSet U ∧ Rd_closed_d U ∧ (∃ su : M.mem S U, GhReadyAt (M:=M) S U su) ∧
    LimitCrossValues_d κ U ∧ (∀ i, M.mem i κ ↔ M.mem i U ∧ M.IsOrdinal i) := by
  have cl := fun i (ik : M.mem i κ) => gh_club_target Z real wk reg ar seed ik
  have lim := reg.isLimitOrdinal
  have tr := seed.transitive
  have tu := ja_transitive_l S P₀ tr ju.2
  have sub := ja_ordinal_subset_l P₀ tr lim.1 ju.2
  have su := gh_club_seed_inside Z lim ju
  have rs : M.mem R S := by
    obtain ⟨p,pair,_,ps,_⟩ := seed
    exact tr p ps R ((pair R).mpr (.inr rfl))
  have vals := gh_club_all_values Z lim ju cl tr su
  exact ⟨tu,plain_jensen_limit_rud Z lim ju,
    ⟨su,gh_club_jensen_ready Z lim ju cl tr su,vals,
      gh_club_basis_ready Z real lim tr ju wk rs su⟩,
    limit_cross_values_of_native Z lim.1 tu su sub vals,
    fun i => ⟨fun ik => ⟨sub i ik,lim.1.mem ik⟩,fun ⟨iu,oi⟩ => gh_club_ordinal_cut Z lim ju cl iu oi⟩⟩

include real wk reg ar seed ju in
theorem gh_cut_ordinal_bounded (xu : M.mem X U) (oa : M.IsOrdinal a)
    (sub : M.MemberSubset a X) : M.mem a κ := by
  obtain ⟨i,ik,L,jl,xl⟩ := (ja_limit_l S P₀ reg.isLimitOrdinal ju.2 X).mp xu
  obtain ⟨d,dk,B,V,jb,rank,bv⟩ := gh_club_low Z real wk reg ar seed ik
  have xb : M.mem X B := (ja_value_unique_l S P₀ jl jb) ▸ xl
  have xv := v_transitive_l J rank B bv X xb
  obtain ⟨b,W,bd,rw,xw⟩ := (ZF.v_unfold_l J Z rank X).mp xv
  have av := (ZF.v_unfold_l J Z rank a).mpr ⟨b,W,bd,rw,fun t h => xw t (sub t h)⟩
  exact reg.isCardinal.1.transitive d dk _ (ZF.v_ordinal_height_l Z rank oa av)

#print axioms gh_cut_ready
#print axioms gh_cut_ordinal_bounded
end UltimateL.Intro.RankMarker
