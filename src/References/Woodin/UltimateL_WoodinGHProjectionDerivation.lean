import UltimateL_WoodinGHSmallComplement
import UltimateL_Intro_ReflectionSchema

/-! Object-language closure under complementation and closed projection.
The formulas retain the OD requirements on both the tree and its table,
as well as simultaneous thread completeness for internal sequences. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Intro.WeakCollapse

set_predicate GhThreadLaw / ghThreadLaw_m (w P N) in M :=
  ⟪∀ C A, Fn0_d(w,C,A) → (∀ n E, rd_entry0_sat_l(n,E,A) →
    ∃ U, rd_entry0_sat_l(n,U,N) ∧ E ∈ U) → ∃ b, Fn0_d(w,P,b) ∧
      ∀ n E, rd_entry0_sat_l(n,E,A) → ∃ r ∈ E, Fn0_d(n,P,r) ∧ r ⊆ b⟫

set_predicate GhCoherentLaw / ghCoherentLaw_m (P N) in M :=
  ⟪∀ n m U V, rd_entry0_sat_l(n,U,N) → rd_entry0_sat_l(m,V,N) → n ⊆ m →
    Rq_project_at_d(P,n,m,U,V)⟫

set_predicate GhHomLaw / ghHomLaw_m (w P Q G T F) in M using J, Z.1 :=
  ⟪∀ x, Fn0_d(w,w,x) → tp_projection_sat_l(w,w,Q,G,T,x) →
    ∀ N, (∀ n U, rd_entry0_sat_l(n,U,N) ↔ n ∈ w ∧ PrefixMeasureRow_d(w,x,F,n,U)) →
    GhCoherentLaw(P,N) ∧ (∀ n ∈ w, ∃ E, Td_section_test_d(w,P,Q,T,x,N,n,E)) ∧ GhThreadLaw(w,P,N)⟫

set_predicate GhRowLaw / ghRowLaw_m (w P F) in M :=
  ⟪∀ s n U, n ∈ w → Fn0_d(n,w,s) → rd_entry0_sat_l(s,U,F) →
    ∃ X, Rq_words_d(n,P,X) ∧ FilterZF.maximal_sat_d(X,U) ∧ FilterZF.Cc_d(w,X,U)⟫

set_option maxHeartbeats 1700000 in
set_predicate GhHomBelow / ghHomBelow_m (w θ E) in M using Z, J, Z.1 :=
  ⟪∃ P Q I G T C F, P ∈ θ ∧ fseq_space_sat_l(w,w,I) ∧
    Formula.satisfies_isCartesianProduct_iff(Q,w,P) ∧ fseq_space_sat_l(w,Q,G) ∧
    Tree_d(G,T) ∧ Od_d(T) ∧ Od_d(F) ∧ Fn0_d(I,C,F) ∧ GhRowLaw(w,P,F) ∧
    GhHomLaw(w,P,Q,G,T,F) ∧ ∀ x, Fn0_d(w,w,x) → (tp_projection_sat_l(w,w,Q,G,T,x) ↔ x ∈ E)⟫

set_predicate GhClosedPair / ghClosedPair_m (w B x y) in M :=
  ⟪∀ n s t, n ∈ w → Fn0_d(n,w,s) → s ⊆ x → Fn0_d(n,w,t) → t ⊆ y → rd_entry0_sat_l(s,t,B)⟫

set_option maxHeartbeats 2000000 in
set_predicate GhClosure / ghClosure_m () bound in M using Z, Z.1, J, K :=
  ⟪∀ w R θ, baire_sat_l(w,R) → dc_sat_l(w) → Theta(R,θ) →
    ∀ E, GhHomBelow(w,θ,E) →
      (∃ A, (∀ x, x ∈ A ↔ x ∈ R ∧ x ∉ E) ∧ GhHomBelow(w,θ,A)) ∧
      ∀ B, Od_d(B) → ∃ A, (∀ x, x ∈ A ↔ x ∈ R ∧
        ∃ y, Fn0_d(w,w,y) ∧ GhClosedPair(w,B,x,y) ∧ y ∈ E) ∧ GhHomBelow(w,θ,A)⟫

noncomputable def ghClosureSentence : Sentence :=
  Sentence.ofFormula ghClosure_m ghClosure_m_freeClosed

set_option maxHeartbeats 1300000 in
theorem gh_closure_derivation : Derives ZFAD ghClosureSentence := by
  apply FirstOrderSemantics.complete_l (complete_ext (.zf .extensionality))
  intro V C
  have D : V.Models ZF := ⟨C.1,fun s hs => C.2 s (.zf hs)⟩
  have ad := (ad_axiom_sat_l (ZF.modelsKP D)).mp (C.2 _ .ad)
  intro f
  apply (ghClosure_sat_l D (⟨Fin.elim0,f⟩ : Env V 0)).mpr
  intro w R θ real dc th E pos
  have h : GhPositiveBelow D w θ E := pos
  have mem x (xf : Fn0_d w w x) := (real.2 x).mpr (fn0_function_l (ZF.modelsKP D) xf)
  constructor
  · obtainₛ A,read := ⟪x ∈ R | x ∉ E⟫
    exact ⟨A,read,gh_small_complement D real ad dc th h fun x xf =>
      (read x).trans ⟨And.right,fun ne => ⟨mem x xf,ne⟩⟩⟩
  · intro B ob
    obtainₛ A,read := ⟪x ∈ R | ∃ y, Fn0_d(w,w,y) ∧ GhClosedPair(w,B,x,y) ∧ y ∈ E⟫
    exact ⟨A,read,gh_closed_projection D real ad dc th h ob fun x xf =>
      (read x).trans ⟨And.right,fun yes => ⟨mem x xf,yes⟩⟩⟩

#print axioms gh_closure_derivation
end UltimateL.Intro.RankMarker
