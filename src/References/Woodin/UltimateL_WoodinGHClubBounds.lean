import UltimateL_WoodinGHClubCover
import UltimateL_WoodinGHPlayChoice
import UltimateL_WoodinGHFiniteModulus

/-! All indices and bounds are internal. Only ordinal-indexed choices are needed,
even when the seed admits a surjection onto the cut. -/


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

variable (hw : M.IsOmega w) (wk : M.mem w κ) (reg : M.IsRegularCardinal J κ)
    (tr : M.TransitiveSet S)

include reg in
theorem gh_club_short_choice (ak : M.mem a κ)
    (total : ∀ i, M.mem i a → ∃ j, M.mem j κ ∧ Rd_entry_d i j F) :
    ∃ z, M.mem z κ ∧ ∀ i, M.mem i a → ∃ j, M.mem j z ∧ Rd_entry_d i j F := by
  obtain ⟨f,ff,pick⟩ := gh_play_choice Z reg.isCardinal.1 ⟨a,ak⟩ a total
  have fn := fn0_function_l K ff
  obtainₛ V,ran := ⟪ranₛ(f)⟫ via fn
  obtain ⟨β,bk,bound⟩ := (reg.range_bounded_of_domain_mem Z J ak fn ran).exists_bound
  obtain ⟨z,zk,bz⟩ := reg.isLimitOrdinal.2.2 β bk
  refine ⟨z,zk,fun i ia => ?_⟩
  obtain ⟨j,_,ij⟩ := ff.2.1 i ia
  exact ⟨j,(bound j ((ran j).mpr ⟨i,ij⟩)).elim (fun e => e.symm ▸ bz)
    (fun jb => (reg.isCardinal.1.mem zk).transitive β bz j jb),pick i ia j ij⟩

include hw wk reg tr in
theorem gh_club_larger (ak : M.mem a κ) (bk : M.mem b κ) :
    ∃ d, M.mem d κ ∧ M.mem a d ∧ M.mem b d ∧
      ∃ D, Relative.Ja_value_d S d D ∧ M.TransitiveSet D ∧ Rd_closed_d D ∧ M.MemberSubset d D := by
  obtain ⟨i,ik,ai,bi⟩ := gh_max_nat Z reg.isCardinal.1 ak bk
  obtain ⟨d,_,lim,id',dk,_⟩ := ZF.oa_omega_bound_l Z J hw reg.isLimitOrdinal reg wk ik
  have lt x (xk : M.mem x κ) (xi : M.MemberSubset x i) : M.mem x d := by
    rcases KP.ordinal_trichotomy_l K (reg.isCardinal.1.mem xk) (reg.isCardinal.1.mem ik) with rfl|h|h
    · exact id'
    · exact lim.1.transitive i id' x h
    · exact (KP.mem_irrefl_d K i (xi i h)).elim
  obtain ⟨D,jd⟩ := ja_value_exists_l S P₀ d
  exact ⟨d,dk,lt a ak ai,lt b bk bi,D,jd,ja_transitive_l S P₀ tr jd,
    plain_jensen_limit_rud Z lim ⟨lim.1,jd⟩,ja_ordinal_subset_l P₀ tr lim.1 jd⟩

theorem gh_club_cert_mono {n} {φ : S1_binary n} {ρ : Env M n}
    (sub : M.MemberSubset B C) (h : Si_cert_d B φ ρ X Y) :
    Si_cert_d C φ ρ X Y := by
  obtain ⟨W,wb,cert⟩ := h
  exact ⟨W,sub W wb,cert⟩

#print axioms gh_club_short_choice
#print axioms gh_club_larger
#print axioms gh_club_cert_mono
end UltimateL.Intro.RankMarker
