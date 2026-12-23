import UltimateL_WoodinGHUnionHeight
import UltimateL_WoodinGHOmegaOneCover

/-! The cut includes ω₁ and consists, apart from zero, exactly of the lengths of all presented norms. No closure of the pointclass under ordinal unions is assumed. -/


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

variable {U W I Ω θ : M.Domain}

variable (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
variable (un : GhSCSUniverse Z w R f g U)

variable {κ δ η ν ξ α β γ ε : M.Domain}

include real idx ad dc th un in
theorem gh_union_omega : M.mem w U := by
  obtain ⟨Ω,one⟩ := ZF.exists_hartogsNumber Z J w
  obtain ⟨F,inj,_⟩ := ZF.exists_identityBijection Z J w
  have wo := (one.2 w (real.1.isOrdinal K)).mpr ⟨F,inj⟩
  exact (un w).mpr ⟨Ω,wo,gh_union_norm_quotient Z real idx ad dc th one.1
    (gh_omega_one_presented_norm Z real ad dc th one)⟩

include real idx ad dc th un in
theorem gh_union_of_norm (ok : M.IsOrdinal κ) (norm : GhPresentedNorm Z w R θ κ) :
    M.mem κ U := by
  by_cases sub : M.MemberSubset w κ
  · obtain ⟨η,oh,su⟩ := KP.ordinal_successor_l K ok
    obtain ⟨H,hinj,_⟩ := ZF.equinumerous_successor_of_omegaSubset Z J real.1 sub su
    exact (gh_union_ordinal_iff Z real idx ad dc th un ok oh su).mpr
      (gh_presented_norm_cardinal_bound Z real ad dc th ok norm ⟨H,hinj⟩ ⟨κ,su.predecessor_mem⟩)
  have kw : M.mem κ w := by
    rcases KP.ordinal_trichotomy_l K ok (real.1.isOrdinal K) with eq|lt|gt
    · exact (sub (eq ▸ fun _ => id)).elim
    · exact lt
    exact (sub (ok.transitive.memberSubset gt)).elim
  exact gh_parameter_transitive Z un w (gh_union_omega Z real idx ad dc th un) _ kw

include real idx ad dc th un in
theorem gh_union_norm_iff (ok : M.IsOrdinal κ) (ne : ∃ i, M.mem i κ) :
    M.mem κ U ↔ GhPresentedNorm Z w R θ κ := by
  refine ⟨?_,gh_union_of_norm Z real idx ad dc th un ok⟩
  intro ku
  obtain ⟨η,oh,su⟩ := KP.ordinal_successor_l K ok
  exact gh_presented_norm_cardinal_bound Z real ad dc th oh
    (gh_union_successor_norm Z real idx ad dc th un ok su ku)
    (ZF.exists_inclusionInjection Z J (fun i ik => (su i).mpr (.inl ik))) ne

include real idx ad dc th un in
theorem gh_union_omega_one (one : M.IsHartogsNumber J Ω w) : M.mem Ω U :=
  gh_union_of_norm Z real idx ad dc th un one.1 (gh_omega_one_presented_norm Z real ad dc th one)

#print axioms gh_union_omega
#print axioms gh_union_of_norm
#print axioms gh_union_norm_iff
#print axioms gh_union_omega_one
end UltimateL.Intro.RankMarker
