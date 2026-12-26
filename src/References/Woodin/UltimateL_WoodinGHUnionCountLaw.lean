import UltimateL_WoodinGHUnionCountPass

/-! Object-level countability of the union of all UB-seed HOD reals. The formula reads the original relative HOD predicate at each seed. -/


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

variable {κ δ η ν ξ α β γ ε : M.Domain}

variable {N O ρ σ τ V' T' P' L' i' j' : M.Domain}


noncomputable def ghUnionReadHod : BinarySchema 0 :=
  ⟨closedₛ[readsHOD_closed] readsHOD⟩

include Z in
theorem gh_union_read_capture {Γ : M.Domain} (xr : M.mem x R) :
    (∃ A, M.mem A Γ ∧ ∃ p S, Pair_d M p A R ∧ Tc_d p S ∧
      ghUnionReadHod.denote (⟨Fin.elim0,fun _ => x⟩ : Env M 0) x S) ↔
      RealCapture Z R Γ x := by
  simp only [ghUnionReadHod,BinarySchema.read_open]
  constructor
  · rintro ⟨A,ag,p,S,pair,tc,read⟩
    have seed : Seed (M:=M) A R S := ⟨p,pair,tc⟩
    have xs := la_transitive_l S (ZF.models_kpi_l Z) seed.transitive (seed.contains_right Z) xr
    exact ⟨A,S,ag,seed,(readsHOD_iff Z (fun _ => x) seed.transitive xs).mp read⟩
  rintro ⟨A,S,ag,seed,hit⟩
  have xs := la_transitive_l S (ZF.models_kpi_l Z) seed.transitive (seed.contains_right Z) xr
  have read := (readsHOD_iff Z (fun _ => x) seed.transitive xs).mpr hit
  obtain ⟨p,pair,tc⟩ := seed
  exact ⟨A,ag,p,S,pair,tc,read⟩

set_option maxHeartbeats 5000000 in
set_predicate GhUnionCountLaw / ghUnionCountLaw_m () bound in M using Z, Z.1, J, K :=
  ⟪∀ w R Γ, baire_sat_l(w,R) → TopGamma(w,R,Γ) →
    ∃ B ∈ Γ, Formula.satisfies_cardinalLessOrEqual_iff(B,w) ∧
      ∀ x, x ∈ B ↔ x ∈ R ∧ ∃ A ∈ Γ, ∃ p S, pair_sat_l(p,A,R) ∧ tc_sat_l(p,S) ∧
        binary_pred_anchor_l[ghUnionReadHod] (rowₛ[] , x, S, x)⟫

noncomputable def ghUnionCountSentence : Sentence :=
  Sentence.ofFormula ghUnionCountLaw_m ghUnionCountLaw_m_freeClosed

set_option maxHeartbeats 3000000 in
theorem gh_union_count_derivation : Derives (withWoodins traceSentence) ghUnionCountSentence := by
  apply withWoodins_derive
  intro V C cnt pc tr
  let D := ZFC.models_zf_l C
  intro env
  apply (ghUnionCountLaw_sat_l D (⟨Fin.elim0,env⟩ : Env V 0)).mpr
  intro w R Γ rv good
  obtain ⟨v,U,H,lo,g,h⟩ := (satisfies_trace D).mp tr
  have ev := lo.1.eq_l C.1 rv.1
  subst v
  have eu := baire_unique_l (pairs C) C.1 lo rv
  subst U
  have eq := C.1.eq_of_same_members H Γ fun a => (g a).trans (good a).symm
  subst H
  obtain ⟨B,bg,sm,law,_⟩ := gh_union_count_pass C cnt pc rv good h
  exact ⟨B,bg,sm,fun x => (law x).trans (and_congr_right fun xr =>
    (gh_union_read_capture D (Γ:=Γ) xr).symm)⟩

#print axioms gh_union_read_capture
#print axioms gh_union_count_derivation
end UltimateL.Intro.RankMarker
