import UltimateL_WoodinGHConjunction

/-! Internal closure of continuous operations under conjunction.
Both inputs vary with the same table, their supports may differ,
and neither input is required to have a tree. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Intro.WeakCollapse
variable {w R θ P I D X F p T A E : M.Domain}
  (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
  (pt : M.mem P θ) (index : Fseq_space_d J w w I)

variable (ox : Od_d X) (cover : GhPoolCover Z R X)
    {q H U L J₀ : M.Domain} {test : M.Domain → M.Domain → Prop}

set_predicate GhEvaluates / ghEvaluates_m (w p T F x) in M :=
  ⟪∃ A, rd_entry0_sat_l(F,A,T) ∧ GhAccept(w,p,A,x)⟫

theorem gh_evaluates_iff {x : M.Domain} (op : GhContinuousMap Z w θ I X p T E)
    (fa : Rd_entry_d F A T) :
    GhEvaluates (M := M) w p T F x ↔ GhAccept (M := M) w p A x := by
  obtain ⟨_,tf⟩ := op.1.2.2.1
  refine ⟨?_,fun yes => ⟨A,fa,yes⟩⟩
  rintro ⟨B,fb,h⟩
  obtain rfl := (fn0_function_l K tf).1.2 _ _ _ fa fb
  exact h

theorem gh_compute_eval (op : GhContinuousMap Z w θ I X p T E) :
    GhComputes Z w θ I X (GhEvaluates (M := M) w p T) :=
  ⟨p,T,E,op,fun _ _ fa _ _ => (gh_evaluates_iff Z op fa).symm⟩

set_option maxHeartbeats 1800000 in
set_predicate GhConjoin / ghConjoin_m (w θ I X) in M using Z, Z.1, J :=
  ⟪∀ p T E q U L, GhContinuousMap(w,θ,I,X,p,T,E) → GhContinuousMap(w,θ,I,X,q,U,L) →
    ∃ r V B, GhContinuousMap(w,θ,I,X,r,V,B) ∧ ∀ F ∈ X, ∀ x, Fn0_d(w,w,x) →
      (GhEvaluates(w,r,V,F,x) ↔ GhEvaluates(w,p,T,F,x) ∧ GhEvaluates(w,q,U,F,x))⟫

include real ad dc th index ox cover in
theorem gh_conjoin : GhConjoin Z w θ I X := by
  intro p T E q U L a b
  obtain ⟨r,V,B,g,h⟩ := gh_compute_and Z real ad dc th index ox cover
    (gh_compute_eval Z a) (gh_compute_eval Z b)
  refine ⟨r,V,B,g,?_⟩
  intro F fx x xf
  obtain ⟨A,fa⟩ := gh_operation_value Z g fx
  exact (gh_evaluates_iff Z g fa).trans (h F A fa x xf)

set_option maxHeartbeats 2200000 in
set_predicate GhBooleanClosure / ghBooleanClosure_m () bound in M using Z, Z.1, J, K :=
  ⟪∀ w R θ, baire_sat_l(w,R) → dc_sat_l(w) → Theta(R,θ) →
    ∀ I X, fseq_space_sat_l(w,w,I) → Od_d(X) → GhPoolCover(R,X) → GhConjoin(w,θ,I,X)⟫

noncomputable def ghBooleanClosureSentence : Sentence :=
  Sentence.ofFormula ghBooleanClosure_m ghBooleanClosure_m_freeClosed

set_option maxHeartbeats 2000000 in
theorem gh_boolean_derivation : Derives ZFAD ghBooleanClosureSentence := by
  apply FirstOrderSemantics.complete_l (complete_ext (.zf .extensionality))
  intro V C
  have D : V.Models ZF := ⟨C.1,fun s hs => C.2 s (.zf hs)⟩
  have ad := (ad_axiom_sat_l (ZF.modelsKP D)).mp (C.2 _ .ad)
  intro f
  apply (ghBooleanClosure_sat_l D (⟨Fin.elim0,f⟩ : Env V 0)).mpr
  intro w R θ real dc th I Y index oy cover
  exact gh_conjoin D real ad dc th index oy cover

#print axioms gh_evaluates_iff
#print axioms gh_compute_eval
#print axioms gh_conjoin
#print axioms gh_boolean_derivation
end UltimateL.Intro.RankMarker
