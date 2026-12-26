import UltimateL_WoodinGHFourTests

/-! A schema of original-kernel proofs. Each external real template
produces a separate sentence, with no satisfaction predicate for the universe. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open InnerModel.Relative UltimateL.Intro.WeakCollapse
variable (φ : Rt_form_m 4)

noncomputable def ghRTFour_m {n} (Y R z x f g : Term n) : Formula 1 n :=
  rt_lower_m φ Y R (fun i => [z,x,f,g].get i)

theorem ghRTFour_m_freeClosed {n} (Y R z x f g : Term n)
    (a : Y.freeSupport = []) (b : R.freeSupport = []) (c : z.freeSupport = [])
    (d : x.freeSupport = []) (e : f.freeSupport = []) (h : g.freeSupport = []) :
    (ghRTFour_m φ Y R z x f g).FreeClosed :=
  rt_lower_closed_l φ Y R _ a b
    (Fin.cases c (Fin.cases d (Fin.cases e (Fin.cases h (fun j => j.elim0)))))

attribute [local simp] ghRTFour_m_freeClosed

def GhRTFour (Y R z x f g : M.Domain) : Prop :=
  Rt_truth_d Y R φ (fun i => [z,x,f,g].get i)

theorem ghRTFour_sat_l (hE : Extensional M) {n} (ρ : Env M n) (Y R z x f g : Term n) :
    Formula.satisfies ρ (ghRTFour_m φ Y R z x f g) ↔
      GhRTFour φ (Y.eval ρ) (R.eval ρ) (z.eval ρ) (x.eval ρ) (f.eval ρ) (g.eval ρ) := by
  have eq : (fun i : Fin 4 => ([z,x,f,g].get i).eval ρ) =
      fun i => [z.eval ρ,x.eval ρ,f.eval ρ,g.eval ρ].get i :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))))
  exact (rt_lower_sat_l hE φ ρ Y R (fun i => [z,x,f,g].get i)).trans
    (Iff.of_eq (congrArg (Rt_truth_d (Y.eval ρ) (R.eval ρ) φ) eq))

set_option maxHeartbeats 2500000 in
set_predicate GhTemplateOp / ghTemplateOp_m (w R θ P I D X x f g) in M using Z, J, Z.1, φ :=
  ⟪∃ p T E, GhContinuousMap(w,θ,I,X,p,T,E) ∧ ∀ F ∈ X, ∀ Y, GhAcceptedSet(w,R,P,F,Y) →
    ∀ z ∈ R, GhEvaluates(w,p,T,F,z) ↔ ghRTFour_sat_l(Y,R,z,x,f,g)⟫

set_option maxHeartbeats 2500000 in
set_predicate GhTemplateClosure / ghTemplateClosure_m () bound in M using Z, Z.1, J, K, φ :=
  ⟪∀ w R θ, baire_sat_l(w,R) → dc_sat_l(w) → Theta(R,θ) →
    ∀ P ∈ θ, ∀ I D X, fseq_space_sat_l(w,w,I) → Od_d(X) → GhPoolCover(R,X) → GhFamily(w,P,I,D,X) →
    ∀ x ∈ R, ∀ f ∈ R, ∀ g ∈ R, Od_d(x) → Od_d(f) → Od_d(g) → GhTemplateOp(w,R,θ,P,I,D,X,x,f,g)⟫

noncomputable def ghTemplateClosureSentence : Sentence :=
  Sentence.ofFormula (ghTemplateClosure_m φ) (ghTemplateClosure_m_freeClosed φ)

set_option maxHeartbeats 2000000 in
theorem gh_template_derivation : Derives ZFAD (ghTemplateClosureSentence φ) := by
  apply FirstOrderSemantics.complete_l (complete_ext (.zf .extensionality))
  intro V C
  have D : V.Models ZF := ⟨C.1,fun s hs => C.2 s (.zf hs)⟩
  have ad := (ad_axiom_sat_l (ZF.modelsKP D)).mp (C.2 _ .ad)
  intro u
  apply (ghTemplateClosure_sat_l D φ (⟨Fin.elim0,u⟩ : Env V 0)).mpr
  intro w R θ real dc th P pt I B X index ox cover fam x xr f fr g gr odx odf odg
  exact gh_four_tests D real ad dc th pt index ox cover fam xr fr gr odx odf odg φ

#print axioms ghRTFour_m_freeClosed
#print axioms ghRTFour_sat_l
#print axioms gh_template_derivation
end UltimateL.Intro.RankMarker
