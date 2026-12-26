import UltimateL_WoodinGHSCSCarrierSeparation
import UltimateL_WoodinGHDigitRange
import UltimateL_WoodinGHVoteLowRetract

/-! The small names for members of reals can be confined to a countable transitive part of V_ω. This keeps them disjoint from all reals, including in nonstandard models. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax
variable {w R X Y T L V A B C D E F G H P Q S a b c d e f g h i j k l m n o p q r s t u v x y z
  a' b' c' x' y' u' v' z' : M.Domain}
variable (hw : M.IsOmega w) (real : Baire_d J w R) (idx : Kc_index_d J w f g)

include hw in
theorem gh_parameter_finite (rank : V_d J w V) (xf : Fn0_d w w x) : ¬ M.mem x V := by
  intro xv
  obtain ⟨n,W,nw,h,here⟩ := (ZF.v_limit_mem_l J Z rank (hw.isLimitOrdinal K).2.2 x).mp xv
  obtain ⟨j,_,p,pair,px⟩ := xf.2.1 n nw
  obtain ⟨u,up,nu⟩ := (kpair_union_l M pair n).mpr (.inl rfl)
  have tr := v_transitive_l J h
  have inW := tr u (tr p (tr x here p px) u up) n nu
  exact KP.mem_irrefl_d K n (ZF.v_ordinal_height_l Z h ((hw.isOrdinal K).mem nw) inW)

include real in
set_option maxHeartbeats 2400000 in
theorem gh_parameter_small :
    ∃ C E, GhDigitRange (M:=M) w C ∧ Fn0_d w C E ∧
      M.IsSetSurjectiveOnto J E w C ∧ (∀ x, M.mem x R → ¬ M.mem x C) ∧ ¬ M.mem R C := by
  have hw := real.1
  obtain ⟨V,rank⟩ := ZF.v_exists_l J Z (hw.isOrdinal K)
  obtain ⟨A,F,range,_,ff,onto⟩ := gh_digit_range Z hw
  obtainₛ C,read := ⟪x ∈ A | x ∈ V⟫
  have tr : M.TransitiveSet C := by
    intro a ac b ba
    obtain ⟨aa,av⟩ := (read a).mp ac
    exact (read b).mpr ⟨range.1 a aa b ba,v_transitive_l J rank a av b ba⟩
  have digits x (xf : Fn0_d w w x) : M.MemberSubset x C := by
    intro p px
    obtain ⟨i,iw,j,jw,pair⟩ := xf.1 p px
    exact (read p).mpr ⟨range.2 x xf p px,ZF.v_kpair_mem_l Z (hw.isLimitOrdinal K) rank
      (ZF.v_ordinal_mem_l J Z rank iw) (ZF.v_ordinal_mem_l J Z rank jw) pair⟩
  have out x (xr : M.mem x R) (xc : M.mem x C) :=
    gh_parameter_finite Z hw rank (fn0_of_function_l K ((real.2 x).mp xr)) ((read x).mp xc).2
  obtain ⟨h,inj,_⟩ := ZF.exists_rightInverseInjection_of_surjection_from_ordinal Z J
    (hw.isOrdinal K) (fn0_function_l K ff) onto
  obtain ⟨_,inc⟩ := ZF.exists_inclusionInjection Z J (show M.MemberSubset C A from
    fun x xc => ((read x).mp xc).1)
  obtain ⟨id,ii,_⟩ := ZF.exists_identityBijection Z J w
  have idf := fn0_of_function_l K ii.1
  obtain ⟨o,_,ow⟩ := hw.1.1
  obtain ⟨i,_,p,_,pi⟩ := idf.2.1 o ow
  obtain ⟨E,ef,all⟩ := gh_enumerate_small Z (digits id idf p pi)
    (ZF.exists_compositionInjection Z J inc inj)
  have ir := (real.2 id).mpr ii.1
  exact ⟨C,E,⟨tr,digits⟩,ef,all,out,fun rc => out id ir (tr R rc id ir)⟩

#print axioms gh_parameter_finite
#print axioms gh_parameter_small
end UltimateL.Intro.RankMarker
