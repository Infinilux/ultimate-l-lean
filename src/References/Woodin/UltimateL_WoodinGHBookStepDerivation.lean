import UltimateL_WoodinGHBookSuccessor

/-! In the original kernel, a homogeneous membership diagram is preserved by one simultaneous rudimentary step and by adjoining the old domain. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded Pmax InnerModel.Relative

set_option maxHeartbeats 4000000 in
set_predicate GhBookStep / ghBookStep_m () bound in M using Z, Z.1, J, K :=
  ⟪∀ w R θ, baire_sat_l(w,R) → dc_sat_l(w) → Theta(R,θ) →
    ∀ U F, Formula.satisfies_isTransitive_iff(U) → GhDiagram(w,R,θ,U,F) →
      (∀ V, rd_step_sat_l(U,V) → ∀ e ∈ w, Formula.satisfies_isEmpty_iff(e) →
        ∃ G, GhExpand(w,R,e,F,G) ∧ GhDiagram(w,R,θ,V,G)) ∧
      (∀ V, Formula.satisfies_isSuccessor_iff(V,U) → ∀ d ∈ R,
        ∃ G, GhAdjoin(w,R,d,U,F,G) ∧ GhDiagram(w,R,θ,V,G))⟫

noncomputable def ghBookStepSentence : Sentence :=
  Sentence.ofFormula ghBookStep_m ghBookStep_m_freeClosed

set_option maxHeartbeats 2800000 in
theorem gh_book_step_derivation : Derives ZFAD ghBookStepSentence := by
  apply FirstOrderSemantics.complete_l (complete_ext (.zf .extensionality))
  intro V C
  have Z : V.Models ZF := ⟨C.1,fun s hs => C.2 s (.zf hs)⟩
  have ad := (ad_axiom_sat_l (ZF.modelsKP Z)).mp (C.2 _ .ad)
  intro f
  apply (ghBookStep_sat_l Z (⟨Fin.elim0,f⟩ : Env V 0)).mpr
  intro w R θ real dc th U F tr diag
  constructor
  · intro W step e ew ez
    obtain ⟨G,_,ex⟩ := gh_expand_exists Z real ew diag.1.1 step
    exact ⟨G,ex,gh_expand_diagram Z real ad dc th ew ez tr diag step ex⟩
  intro W succ d dr
  exact gh_successor_diagram Z real ad dc th tr diag dr succ

#print axioms gh_book_step_derivation
end UltimateL.Intro.RankMarker
