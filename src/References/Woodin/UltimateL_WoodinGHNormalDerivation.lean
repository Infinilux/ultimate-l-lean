import UltimateL_WoodinGHWadgeTable

/-! The normalization equivalence and the two closure operations
as one ZF + AD sentence with internal dependent choice. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Intro.Remark44.Bounded

set_option maxHeartbeats 3500000 in
set_predicate GhNormalClosure / ghNormalClosure_m () bound in M using Z, Z.1, J, K :=
  ⟪∀ w R θ I, baire_sat_l(w,R) → dc_sat_l(w) → Theta(R,θ) → fseq_space_sat_l(w,w,I) →
    ∀ E, E ⊆ R →
      (GhRawHom(w,θ,E) ↔ GhPresented(w,R,θ,E)) ∧
      (GhPresented(w,R,θ,E) →
        (∀ A, GhRed_d(R,I,A,E) → GhPresented(w,R,θ,A)) ∧
        ∀ B, ∃ A, (∀ x, x ∈ A ↔ x ∈ R ∧
          ∃ y, Fn0_d(w,w,y) ∧ GhClosedPair(w,B,x,y) ∧ y ∈ E) ∧ GhPresented(w,R,θ,A))⟫

noncomputable def ghNormalClosureSentence : Sentence :=
  Sentence.ofFormula ghNormalClosure_m ghNormalClosure_m_freeClosed

set_option maxHeartbeats 2200000 in
theorem gh_normal_closure_derivation : Derives ZFAD ghNormalClosureSentence := by
  apply FirstOrderSemantics.complete_l (complete_ext (.zf .extensionality))
  intro V C
  have D : V.Models ZF := ⟨C.1,fun s hs => C.2 s (.zf hs)⟩
  have ad := (ad_axiom_sat_l (ZF.modelsKP D)).mp (C.2 _ .ad)
  intro f
  apply (ghNormalClosure_sat_l D (⟨Fin.elim0,f⟩ : Env V 0)).mpr
  intro w R θ I real dc th index E sub
  refine ⟨⟨gh_normalize D real ad dc th sub,gh_denormalize D real ad dc th⟩,?_⟩
  intro pos
  refine ⟨fun _ h => gh_presented_down D real ad dc th index pos h,?_⟩
  intro B
  obtainₛ A,read := ⟪x ∈ R | ∃ y, Fn0_d(w,w,y) ∧ GhClosedPair(w,B,x,y) ∧ y ∈ E⟫
  exact ⟨A,read,(gh_plain_project D real ad dc th (gh_denormalize D real ad dc th pos)
    (fun x a => ((read x).mp a).1) (J₀ := B) fun x xf =>
      (read x).trans (and_iff_right ((real.2 x).mpr (fn0_function_l (ZF.modelsKP D) xf)))).1⟩

#print axioms gh_normal_closure_derivation
end UltimateL.Intro.RankMarker
