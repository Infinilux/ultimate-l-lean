import UltimateL_WoodinGHPathAggregate
import UltimateL_WoodinGHThinDerivation

/-! The full ZF + AD scheme. Quantify over the ordinal and the
whole real extension in the object language, with a single HOD
cover for the resulting union and DC as an antecedent. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax

variable {w R κ P δ A G T f g B L U x y i j a b c t r s n m u v p q z : M.Domain}
variable (hw : M.IsOmega w) (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
variable (pr : M.IsCartesianProduct J P w κ) (outer : M.IsCartesianProduct J A P δ)
    (words : Fseq_space_d J w P G)
variable {l d : M.Domain → M.Domain} (co : GhCoordinates (M:=M) w l d)

variable (ez : ∀ t, ¬ M.mem t z) (zw : M.mem z w) (idx : Kc_index_d J w f g)
variable (ψ : Kh_form_m 2)

attribute [local simp] ghHcLiteral_m_freeClosed

set_option maxHeartbeats 6000000 in
set_predicate GhPathFamily / ghPathFamily_m () bound in M using Z, Z.1, J, K, ψ :=
  ⟪∀ w R e, baire_sat_l(w,R) → dc_sat_l(w) → Formula.satisfies_isEmpty_iff(e) →
    ∃ D, Hod_d(D) ∧ Formula.satisfies_cardinalLessOrEqual_iff(D,w) ∧
      (∃ U h, Hod_d(U) ∧ Hod_d(h) ∧ Kc_cover_d(w,U,h,D)) ∧ (∀ x ∈ D, Hod_d(x)) ∧
      ∀ x, x ∈ D ↔ x ∈ R ∧ ∃ q, Formula.satisfies_isOrdinal_iff(q) ∧
        Formula.satisfies_cardinalLessOrEqual_iff(q,w) ∧ ghHcLiteral_sat_l(w,e,x,q) ∧
        ∃ B, Formula.satisfies_cardinalLessOrEqual_iff(B,w) ∧
          ∀ y, y ∈ B ↔ y ∈ R ∧ ghHcLiteral_sat_l(w,e,y,q)⟫

noncomputable def ghPathFamilySentence : Sentence :=
  Sentence.ofFormula (ghPathFamily_m ψ) (ghPathFamily_m_freeClosed ψ)

set_option maxHeartbeats 4200000 in
theorem gh_path_family_derivation : Derives ZFAD (ghPathFamilySentence ψ) := by
  apply FirstOrderSemantics.complete_l (complete_ext (.zf .extensionality))
  intro V C
  have Y : V.Models ZF := ⟨C.1,fun s hs => C.2 s (.zf hs)⟩
  have deter := (ad_axiom_sat_l (ZF.modelsKP Y)).mp (C.2 _ .ad)
  intro env
  apply (ghPathFamily_sat_l Y ψ (⟨Fin.elim0,env⟩ : Env V 0)).mpr
  intro w R e re choice empty
  obtain ⟨D,hd,cert,read,all⟩ := gh_path_joint_hod Y re deter choice empty ψ
  obtain ⟨U,h,hu,hh,cover⟩ := cert
  have small := gh_thin_small Y re.1 (D:=D) ⟨U,h,cover⟩
  refine ⟨D,hd,small,⟨U,h,hu,hh,cover⟩,all,?_⟩
  intro x
  refine ((read x).trans (gh_path_aggregate Y re ψ)).trans (and_congr_right fun xr => ?_)
  constructor
  · rintro ⟨q,qh,hit⟩
    obtain ⟨test,ord,narrow⟩ := (gh_path_filter Y re ψ xr qh).mp hit
    exact ⟨q,ord,gh_thin_small Y re.1 qh,test,narrow⟩
  rintro ⟨q,ord,cnt,test,narrow⟩
  have qh := gh_counted_subset Y re.1 ord.transitive cnt (show V.MemberSubset q q from fun _ => id)
  exact ⟨q,qh,(gh_path_filter Y re ψ xr qh).mpr ⟨test,ord,narrow⟩⟩

#print axioms gh_path_family_derivation
end UltimateL.Intro.RankMarker
