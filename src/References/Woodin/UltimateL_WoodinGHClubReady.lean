import UltimateL_WoodinGHClubBasis
import UltimateL_WoodinGHCountableUnion

/-! Full native readiness on a club below an uncountable regular cardinal.
The cofinal form fits the original decoder support argument. -/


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


include real wk reg ar seed in
theorem gh_club_ready :
    ∃ H, Oc_club_d κ H ∧ ∀ b, M.mem b H → M.mem w b ∧ M.IsLimitOrdinal b ∧
      ∀ C, Relative.Ja_value_d S b C → M.TransitiveSet C ∧ Rd_closed_d C ∧
        ∃ sc : M.mem S C, GhReadyAt (M:=M) S C sc := by
  obtain ⟨D,cd,good⟩ := gh_club_targets Z real wk reg ar seed
  obtain ⟨L,lc,tail⟩ := oc_tail_club_l K reg.isLimitOrdinal wk
  obtain ⟨H,hc,read⟩ := oc_inter_club_l J Z real.1 wk reg cd lc
  refine ⟨H,hc,fun b bh => ?_⟩
  obtain ⟨bd,bl⟩ := (read b).mp bh
  have wb := ((tail b).mp bl).2
  obtain ⟨lim,cl⟩ := good b bd
  refine ⟨wb,lim,fun C jc => ?_⟩
  have tr := seed.transitive
  have rs : M.mem R S := by
    obtain ⟨p,pair,_,ps,_⟩ := seed
    exact tr p ps R ((pair R).mpr (.inr rfl))
  have lev : Ja_d (M:=M) S b C := ⟨lim.1,jc⟩
  have sc := gh_club_seed_inside Z lim lev
  exact ⟨ja_transitive_l S P₀ tr jc,plain_jensen_limit_rud Z lim lev,sc,
    gh_club_jensen_ready Z lim lev cl tr sc,gh_club_all_values Z lim lev cl tr sc,
    gh_club_basis_ready Z real lim tr lev wb rs sc⟩

include real wk reg ar seed in
theorem gh_club_ready_cofinal (a : M.Domain) (ak : M.mem a κ) :
    ∃ b T, M.mem b κ ∧ M.MemberSubset a b ∧
      Ja_d (M:=M) S b T ∧ M.TransitiveSet T ∧ ∃ st : M.mem S T, GhReadyAt (M:=M) S T st := by
  obtain ⟨H,hc,read⟩ := gh_club_ready Z real wk reg ar seed
  obtain ⟨b,bh,ab⟩ := hc.2 a ak
  obtain ⟨_,lim,all⟩ := read b bh
  obtain ⟨T,jt⟩ := ja_value_exists_l S P₀ b
  obtain ⟨tt,_,st,h⟩ := all T jt
  exact ⟨b,T,hc.1.1 b bh,lim.1.transitive a ab,⟨lim.1,jt⟩,tt,st,h⟩

variable {θ : M.Domain} (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (ok : M.IsOrdinal κ) (small : ∀ i, M.mem i κ → GhUnionClosed Z w R θ i)
    (bad : ¬ GhUnionClosed Z w R θ κ)

include real ar seed ad dc th ok small bad in
theorem gh_club_ready_at_exit (a : M.Domain) (ak : M.mem a κ) :
    ∃ b T, M.mem b κ ∧ M.MemberSubset a b ∧
      Ja_d (M:=M) S b T ∧ M.TransitiveSet T ∧ ∃ st : M.mem S T, GhReadyAt (M:=M) S T st :=
  gh_club_ready_cofinal Z real (gh_exit_uncountable Z real ad dc th ok bad)
    (gh_exit_regular Z real ad dc th ok small bad) ar seed a ak

#print axioms gh_club_ready
#print axioms gh_club_ready_cofinal
#print axioms gh_club_ready_at_exit
end UltimateL.Intro.RankMarker
