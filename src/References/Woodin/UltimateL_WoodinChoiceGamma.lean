import UltimateL_Intro_WeakSingle
import YesMetaZFC.SetTheory.InnerModel.Relative.SingletonOrdinal
import YesMetaZFC.SetTheory.Card.ChoiceCardinality
import Lean.Util.CollectAxioms

/-!
# The remaining choice problem in Woodin Remark 4.4

In the actual internal model L(ℝ,Γ), a single injection of Γ into an
ordinal is sufficient for all of choice. The already proved one-parameter
Jensen code turns this injection into one fixed parameter from which
*every* element is ordinal-definable. Conversely choice supplies such an
injection. This does not construct the injection from V = Ultimate-L.
-/

namespace UltimateL.Intro
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive
open UltimateL.Sealing

universe u

set_option maxHeartbeats 800000 in
private theorem ob_of_injected {M : Structure.{u}} (Z : M.Models ZF) {B f Γ μ E : M.Domain}
    (hf : Ob_d B f) (oμ : M.IsOrdinal μ)
    (inj : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f Γ μ)
    (hE : M.mem E Γ) : Ob_d B E := by
  obtain ⟨α,hα,edge⟩ := inj.1.2.2 E hE
  let φ : UnarySchema 2 := { code := closedₛ Formula.orderedPairMem kpair_convention_l .newest (.bound 1) (.bound 2) }
  let ρ : Env M 2 := ⟨Fin.cases α (fun _ => f), fun _ => f⟩
  exact ob_closed_l Z B φ ρ (Fin.cases (ob_ordinal_l Z B (oμ.mem hα)) (fun _ => hf))
    (fun x => by
      simp only [schema_eval, φ, Formula.satisfies_orderedPairMem_iff (kp_pair_l (ZF.modelsKP Z))]
      exact ⟨fun hx => inj.2 x E α hx edge, fun eq => eq.symm ▸ edge⟩)

section
variable {M : Structure.{u}} (Z : M.Models ZF)
    {w R Γ S : M.Domain} (s : Seed (M := M) Γ R S)
local_alias "N" => relativeModel Z S
local_alias "W" => la_model_zf_l S Z s.transitive
local_alias "J" => kp_pair_l (ZF.modelsKP W)
local_alias "G" => WeakCollapse.gamma Z s

/-- The order is a set of the actual relative model. The same order in
the ambient model without its code in the relative model would not suffice. -/
theorem choice_iff_gamma_injects (real : Baire_d (kp_pair_l (ZF.modelsKP Z)) w R)
    (good : TopGamma (M := M) w R Γ) :
    N.SatisfiesSentence Axioms.choice ↔
      ∃ α f : N.Domain, N.IsOrdinal α ∧ N.IsSetInjectionFromTo J f G α := by
  constructor
  · intro choice
    have C : N.Models ZFC := ⟨W.1, fun t ht => by
      cases ht with
      | zf ht => exact W.2 t ht
      | choice => exact choice⟩
    obtain ⟨α,hα,g,b⟩ := ZFC.cardinal_rep_l J C G
    obtain ⟨f,bf⟩ := ZF.exists_inverseBijection W J b
    exact ⟨α,f,hα.1,⟨bf.1.1,bf.1.2⟩⟩
  · rintro ⟨α,f,hα,hf⟩
    obtain ⟨B,pB⟩ := J.total G f
    obtain ⟨obG,obf⟩ := ob_pair_components_l W B (ob_parameter_l W B) pB
    have all (a : N.Domain) : Ob_d B a := by
      obtain ⟨E,hE,q,_,p,hp,eval⟩ := WeakCollapse.internal_single Z real good s a
      have obE : Ob_d B E := ob_of_injected W obf hα hf hE
      exact ob_trans_l W (ob_pair_l W B obG obE hp) ((ob_code_l J W).mpr ⟨q,eval⟩)
    exact (ja_ob_zfc_l W B all).2 _ .choice

end

/-- The remaining set-sized assertion for Woodin's choice consequence.
It must hold in the relative model, not merely in the ZFC ambient model. -/
def WoodinGammaOrdinal : Prop :=
  ∀ (A : Structure.{0}) (C : A.Models ZFC), (∃ e : Nat → A.Domain, Function.Surjective e) →
    Ultimate (ZFC.models_zf_l C) → ∀ {w R Γ : A.Domain}, Baire_d (pairs C) w R →
      TopGamma (M := A) w R Γ → ∃ S, ∃ s : Seed (M := A) Γ R S,
        let Z := ZFC.models_zf_l C
        let N := relativeModel Z S
        let W := la_model_zf_l S Z s.transitive
        ∃ α f : N.Domain, N.IsOrdinal α ∧
          N.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP W)) f (WeakCollapse.gamma Z s) α

/-- Exact reduction of Remark 4.4 to an ordinal enumeration of Γ. -/
theorem woodinChoice_iff_gammaOrdinal : WoodinChoice ↔ WoodinGammaOrdinal := by
  constructor
  · intro choice A C cnt u w R Γ real good
    obtain ⟨S,s,ac⟩ := choice A C cnt u real good
    have s' : Seed (M := A) Γ R S := ⟨_,fun x => (s.choose_spec.1 x).trans or_comm,s.choose_spec.2⟩
    exact ⟨S,s',(choice_iff_gamma_injects (ZFC.models_zf_l C) s' real good).mp ac⟩
  · intro ord A C cnt u w R Γ real good
    obtain ⟨S,s,inj⟩ := ord A C cnt u real good
    have s' : Seed (M := A) R Γ S := ⟨_,fun x => (s.choose_spec.1 x).trans or_comm,s.choose_spec.2⟩
    exact ⟨S,s',(choice_iff_gamma_injects (ZFC.models_zf_l C) s real good).mpr inj⟩

open Lean in
run_cmd do
  for n in [``choice_iff_gamma_injects, ``woodinChoice_iff_gammaOrdinal] do
    if (← Lean.collectAxioms n).contains ``sorryAx then
      throwError "{n}: unexpected sorryAx"

#print axioms choice_iff_gamma_injects
#print axioms woodinChoice_iff_gammaOrdinal

end UltimateL.Intro
