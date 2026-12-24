import UltimateL_WoodinGHWoodinCountableProjection
import YesMetaZFC.Model.SetTheory.ProjectReflection

/-! # Remove external countability from the AD+DC projection theorem
Every input and the whole existential output code with its universal
real test occur in one pure set-theoretic sentence. Evaluate it in a
countable elementary submodel and reflect its truth, not any chosen
code or generic. The result does not presume external well-foundedness
and does not claim to remove the determinacy assumption. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive Pmax BooleanZF FilterZF
open UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 7800000
set_option maxRecDepth 3500

set_predicate GhWoodinProjectionResult / ghWoodinProjectionResult_m (w R S r f g c) in M using Z,K,Z.1,J :=
  ⟪∃ t, ha_sat_l[false] (r,t) ∧ GhWideCode(w,S,t) ∧ ∀ x ∈ R, GhWideCodeRead(w,S,t,x) ↔
    ∃ y z, y ∈ R ∧ z ∈ R ∧ GhCodePair(w,f,g,x,y,z) ∧ GhWideCodeRead(w,S,c,z)⟫

set_predicate GhWoodinProjectionLaw / ghWoodinProjectionLaw_m () bound in M using Z,K,Z.1,J :=
  ⟪∀ w R S I U r f g c,
    baire_sat_l(w,R) → dc_sat_l(w) → fseq_space_sat_l(w,w,S) →
    FilterZF.maximal_sat_d(I,U) → FilterZF.Cc_d(w,I,U) →
    (∀ x ∈ R, ∃ A ∈ U, ∀ i ∈ A, x ∈ i) →
    (∀ i ∈ I, Formula.satisfies_cardinalLessOrEqual_iff(i,w)) →
    ob_sat_l(r,U) → (Fn0_d(w,w,f) ∧ Fn0_d(w,w,g) ∧
      ∀ k i j, rd_entry0_sat_l(k,i,f) ∧ rd_entry0_sat_l(k,j,g) ↔ i ∈ w ∧ j ∈ w ∧ oc_pair_sat_l(i,j,k)) →
    ha_sat_l[false] (r,c) → GhWideCode(w,S,c) → GhWoodinProjectionResult(w,R,S,r,f,g,c)⟫

noncomputable def ghWoodinProjectionSentence : Sentence :=
  Sentence.ofFormula ghWoodinProjectionLaw_m ghWoodinProjectionLaw_m_freeClosed

theorem gh_woodin_projection_law (ad : AD_d J) : GhWoodinProjectionLaw Z := by
  obtain ⟨b⟩ := M.nonempty
  let ρ : Env M 0 := ⟨Fin.elim0,fun _ => b⟩
  have za : M.Models ZFAD := ⟨Z.1,fun _ h => by
    cases h with
    | zf h => exact Z.2 _ h
    | ad => exact (ad_axiom_sat_l K).mpr ad⟩
  obtain ⟨N,_,theory,η,tr,e,onto⟩ := FirstOrderSemantics.countable_env_l M Z.1 ρ
  have na : N.Models ZFAD := (theory ZFAD).mpr za
  have W : N.Models ZF := (theory ZF).mpr Z
  have nad := (ad_axiom_sat_l (ZF.modelsKP W)).mp (na.2 _ .ad)
  apply (ghWoodinProjectionLaw_sat_l Z ρ).mp
  apply (tr _ ghWoodinProjectionLaw_m_freeClosed).mpr
  apply (ghWoodinProjectionLaw_sat_l W η).mpr
  intro w R S I U r f g c real dc space u cc fine small ou idx hc val
  exact gh_woodin_countable_projection W real nad dc space u cc fine small ou
    ⟨idx.1,idx.2.1,idx.2.2⟩ hc val ⟨e,onto⟩

theorem gh_woodin_projection {w R S I U r f g c : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (space : Fseq_space_d J w w S)
    (u : Maximal_d (ℳ:=M) I U) (cc : Cc_d w I U)
    (fine : ∀ x, M.mem x R → ∃ A, M.mem A U ∧ ∀ i, M.mem i A → M.mem x i)
    (small : ∀ i, M.mem i I → M.CardinalLessOrEqual J i w)
    (ou : Ob_d r U) (idx : Kc_index_d J w f g) (hc : Hb_d r c) (valid : GhWideCode Z w S c) :
    ∃ t, Hb_d r t ∧ GhWideCode Z w S t ∧
      ∀ x, M.mem x R → (GhWideCodeRead Z w S t x ↔ GhWideProjection Z w R S c f g x) :=
  gh_woodin_projection_law Z ad w R S I U r f g c real dc space u cc fine small ou
    ⟨idx.fst,idx.snd,idx.read⟩ hc valid

theorem gh_woodin_projection_derivation : Derives ZFAD ghWoodinProjectionSentence := by
  apply FirstOrderSemantics.complete_l (complete_ext (.zf .extensionality))
  intro V C
  let W : V.Models ZF := ⟨C.1,fun s h => C.2 s (.zf h)⟩
  intro f
  exact (ghWoodinProjectionLaw_sat_l W (⟨Fin.elim0,f⟩ : Env V 0)).mpr
    (gh_woodin_projection_law W ((ad_axiom_sat_l (ZF.modelsKP W)).mp (C.2 _ .ad)))

#print axioms gh_woodin_projection_law
#print axioms gh_woodin_projection
#print axioms gh_woodin_projection_derivation
end UltimateL.Intro.RankMarker
