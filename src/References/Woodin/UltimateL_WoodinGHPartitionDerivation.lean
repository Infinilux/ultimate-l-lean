import UltimateL_WoodinGHCofinalPartition
import UltimateL_Intro_ReflectionSchema

/-! ZF + AD proves cofinality of regular weak partition cardinals
below Θ. The two assignments tested on the club must agree in color. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Intro.WeakCollapse

set_option maxHeartbeats 2000000 in
set_predicate GhWeakCofinal / ghWeakCofinal_m () bound in M using Z.1, J, K :=
  ⟪∀ w R θ, baire_sat_l(w,R) → Theta(R,θ) → ∀ ν ∈ θ, ∃ κ ∈ θ, ν ∈ κ ∧
    Formula.satisfies_isRegularCardinal_iff(κ) ∧
    ∀ A S X δ, δ ∈ κ → Formula.satisfies_cardinalLessOrEqual_iff(A,δ) →
      Formula.satisfies_isSetCodedWellOrder_iff(S,A) → GhCorrectSpace(w,κ,A,S,X) →
      ∀ E, E ⊆ X → ∃ C, Oc_club_d(κ,C) ∧
        ∀ a ∈ X, ∀ b ∈ X, GhInside(a,C) → GhInside(b,C) → (a ∈ E ↔ b ∈ E)⟫

noncomputable def ghWeakPartitionSentence : Sentence :=
  Sentence.ofFormula ghWeakCofinal_m ghWeakCofinal_m_freeClosed

theorem gh_partition_derivation : Derives ZFAD ghWeakPartitionSentence := by
  apply FirstOrderSemantics.complete_l (complete_ext (.zf .extensionality))
  intro V C
  have D : V.Models ZF := ⟨C.1,fun s hs => C.2 s (.zf hs)⟩
  have ad := (ad_axiom_sat_l (ZF.modelsKP D)).mp (C.2 _ .ad)
  intro f
  apply (ghWeakCofinal_sat_l D (⟨Fin.elim0,f⟩ : Env V 0)).mpr
  intro w R θ real th ν vt
  obtain ⟨κ,vk,kt,reg,weak⟩ := gh_cofinal_weak D real ad th ν vt
  refine ⟨κ,kt,vk,reg,?_⟩
  intro A S X δ dk size wo space E sub
  obtain ⟨L,club,p,same⟩ := weak A S X δ dk size wo space E sub
  exact ⟨L,club,fun a ax b bx ha hb => (same a ax ha).trans (same b bx hb).symm⟩

#print axioms gh_partition_derivation
end UltimateL.Intro.RankMarker
