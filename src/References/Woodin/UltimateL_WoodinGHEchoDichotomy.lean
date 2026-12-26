import UltimateL_WoodinGHEchoDecoder
import UltimateL_WoodinGHRichClub

/-! ZF scheme with DC as antecedent. Either the real has a countable
ordinal decoder on a club or a different real answers both challenges. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax

variable (pat : BinarySchema 1) (small large : BinarySchema 0)

set_option maxHeartbeats 6800000 in
set_predicate GhEchoDichotomy / ghEchoDichotomy_m () bound in M using Z, Z.1, K, J :=
  ⟪∀ w R κ A p S, baire_sat_l(w,R) → dc_sat_l(w) → Formula.satisfies_isOrdinal_iff(κ) →
    (∀ i, Formula.satisfies_isOrdinal_iff(i) → (i ∈ κ ↔ Formula.satisfies_cardinalLessOrEqual_iff(i,w))) →
    A ⊆ R → pair_sat_l(p,A,R) → tc_sat_l(p,S) →
    ∃ H, (∀ z, z ∈ H ↔ ∃ V h, Kc_cover_d(w,V,h,z)) ∧
      ∀ T q, Formula.satisfies_isTransitive_iff(T) → H ⊆ T → Formula.satisfies_isOrdinal_iff(q) →
      ∀ x ∈ R, GhRichPoint[pat] (T,q,x) →
        GhRichClub[small] (κ,S,x) ∨ GhRichClub[large] (κ,S,x) ∨
          ∃ y ∈ R, (∃ d ∈ y, ¬ d ∈ x) ∧ GhEchoPlay[pat] (H,w,q,y)⟫

noncomputable def ghEchoDichotomySentence : Sentence :=
  Sentence.ofFormula (ghEchoDichotomy_m pat small large)
    (ghEchoDichotomy_m_freeClosed pat small large)

variable (φ : Formula 1 2) (cl : φ.FreeClosed)

noncomputable def ghEchoOutput (fixed : Bool) : BinarySchema 0 :=
  ghHcRootTest (ghHcCompiled (Kh_form_m.of_formula_l (ghEchoTest φ fixed)
    (gh_echo_test_closed φ cl fixed)))

set_option maxHeartbeats 5800000 in
theorem gh_echo_dichotomy_derivation : Derives ZF (ghEchoDichotomySentence (ghRichAt φ cl)
    (ghEchoOutput φ cl true) (ghEchoOutput φ cl false)) := by
  apply FirstOrderSemantics.complete_l (complete_ext .extensionality)
  intro V W f
  apply (ghEchoDichotomy_sat_l W (ghRichAt φ cl) (ghEchoOutput φ cl true)
    (ghEchoOutput φ cl false) (⟨Fin.elim0,f⟩ : Env V 0)).mpr
  intro w R κ A p S real dc ok law ar pair tc
  obtain ⟨H,space⟩ := gh_hc_exists W dc real
  refine ⟨H,space,?_⟩
  intro T q tt ht oq x xr read
  have inside := fun z h => ht z ((space z).mpr h)
  have point := (gh_rich_point φ cl tt).mp read
  by_cases existsY : ∃ y, V.mem y R ∧ y ≠ x ∧ GhEchoPlay W (ghRichAt φ cl) H w q y
  · obtain ⟨y,yr,ne,profile⟩ := existsY
    exact .inr (.inr ⟨y,yr,gh_rich_digit W real xr yr ne,profile⟩)
  obtain ⟨fixed,c,oc,sc,defn⟩ := gh_echo_identify W real dc φ cl tt inside xr oq point space
    (fun y yr h => Classical.byContradiction fun ne => existsY ⟨y,yr,ne,h⟩)
  have yes := gh_rich_club W real dc _ xr oc sc ar (S:=S) ⟨p,pair,tc⟩ (κ:=κ) ⟨ok,law⟩ defn
  cases fixed
  · exact .inr (.inl yes)
  exact .inl yes

#print axioms gh_echo_dichotomy_derivation
end UltimateL.Intro.RankMarker
