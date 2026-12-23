import YesMetaZFC.SetTheory.Hereditary
import UltimateL_WoodinGHUnionEdgeLaw

/-! The YesMetaZFC H(κ⁺) consists exactly of the values of well-founded relations on κ. -/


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


set_option maxHeartbeats 1650000 in
theorem gh_union_onto_of_le (le : M.CardinalLessOrEqual J T κ) (xt : M.mem x T) :
    ∃ F, M.IsSetFunctionFromTo J F κ T ∧ M.IsSetSurjectiveOnto J F κ T := by
  obtain ⟨H,fn,inj⟩ := le
  obtainₛ (point) F,ff,read := ⟪i ∈ κ ↦ y ∈ T | (y ∈ T ∧ rd_entry0_sat_l(y,i,H)) ∨
    (GhEqual(y,x) ∧ ¬ ∃ t ∈ T, rd_entry0_sat_l(t,i,H))⟫ using J
  case value =>
    intro i _
    by_cases hit : ∃ t, M.mem t T ∧ Rd_entry_d t i H
    · obtain ⟨y,yt,yi⟩ := hit
      refine ⟨y,yt,.inl ⟨yt,yi⟩,?_⟩
      rintro z (⟨_,zi⟩|⟨_,miss⟩)
      · exact inj y z i yi zi
      exact (miss ⟨y,yt,yi⟩).elim
    refine ⟨x,xt,.inr ⟨rfl,hit⟩,?_⟩
    rintro z (hi|⟨eq,_⟩)
    · exact (hit ⟨z,hi⟩).elim
    exact eq.symm
  refine ⟨F,ff,?_⟩
  intro y yt
  obtain ⟨i,ik,yi⟩ := fn.2.2 _ yt
  exact ⟨i,ik,(read _ _).mpr ⟨ik,.inl ⟨yt,yi⟩⟩⟩

set_option maxHeartbeats 2600000 in
theorem gh_union_pull_collapse (pr : M.IsCartesianProduct J W κ κ)
    (tr : M.TransitiveSet T) (ff : M.IsSetFunctionFromTo J F κ T)
    (fo : M.IsSetSurjectiveOnto J F κ T) :
    ∃ P, M.MemberSubset P W ∧ Wc_map_d κ P T F := by
  obtainₛ P,bd,read := ⟪i,j ∈ κ | ∃ u v, rd_entry0_sat_l(i,u,F) ∧
    rd_entry0_sat_l(j,v,F) ∧ u ∈ v⟫ using J
  refine ⟨P,?_,tr,fn0_of_function_l K ff,fo,?_⟩
  · intro t ht
    obtain ⟨a,b,pair⟩ := bd.1 t ht
    obtain ⟨ak,bk⟩ := bd.2 a b ⟨t,pair,ht⟩
    exact (pr t).mpr ⟨a,ak,b,bk,pair⟩
  intro j jk v _ jv u ut
  constructor
  · intro uv
    obtain ⟨i,ik,iu⟩ := fo _ ut
    exact ⟨i,ik,(read _ _).mpr ⟨ik,jk,u,v,iu,jv,uv⟩,iu⟩
  rintro ⟨i,_,ij,iu⟩
  obtain ⟨_,_,a,b,ia,jb,ab⟩ := (read _ _).mp ij
  obtain rfl := ff.1.2 _ _ _ iu ia
  obtain rfl := ff.1.2 _ _ _ jv jb
  exact ab

theorem gh_union_hereditary_iff (ok : M.IsOrdinal κ) (hart : M.IsHartogsNumber J η κ)
    (pr : M.IsCartesianProduct J W κ κ) (hh : H_d J η X) :
    M.mem x X ↔ ∃ P T F, M.MemberSubset P W ∧ Wc_map_d κ P T F ∧ M.mem x T := by
  rw [hh]
  constructor
  · rintro ⟨T,μ,tc,mu,I,ti⟩
    obtain ⟨L,ml⟩ := (hart.2 _ (hart.1.mem mu)).mp mu
    obtain ⟨F,ff,fo⟩ := gh_union_onto_of_le Z (ZF.exists_compositionInjection Z J ti ml) tc.2.1
    obtain ⟨P,pw,wc⟩ := gh_union_pull_collapse Z pr tc.1 ff fo
    exact ⟨P,T,F,pw,wc,tc.2.1⟩
  rintro ⟨P,T,F,_,wc,xt⟩
  obtain ⟨I,ti,_⟩ := ZF.exists_rightInverseInjection_of_surjection_from_ordinal Z J ok
    (fn0_function_l K wc.function) wc.onto
  exact ZF.hmem_of_transitive_l J Z wc.transitive xt
    ((hart.2 _ ok).mpr (ZF.exists_inclusionInjection Z J (fun _ h => h))) ⟨I,ti⟩

#print axioms gh_union_onto_of_le
#print axioms gh_union_pull_collapse
#print axioms gh_union_hereditary_iff
end UltimateL.Intro.RankMarker
