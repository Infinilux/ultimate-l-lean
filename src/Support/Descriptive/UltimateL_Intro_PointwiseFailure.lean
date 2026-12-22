import UltimateL_Intro_PointwiseSentence

/-!
# What the trace equality rules out in the language of ZFC

No external hypotheses enter the incompatibility of trace with
pointwise HOD capture under proper-class Woodins. Deriving trace from
supercompactness still requires the separate §3.7 inputs.
-/

namespace UltimateL.Intro
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing LargeCardinal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}


variable (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

set_predicate HasTrace / hasTrace_m () bound in M using I, Z.1, (ZF.modelsKP Z) :=
  ⟪∃ w R Γ, baire_sat_l(w,R) ∧ TopGamma(w,R,Γ) ∧ trace_sat_l(R,Γ)⟫

noncomputable def traceSentence : Sentence :=
  Sentence.ofFormula hasTrace_m hasTrace_m_freeClosed

theorem satisfies_trace :
    M.SatisfiesSentence traceSentence ↔
      ∃ w R Γ, Baire_d I w R ∧ TopGamma (M := M) w R Γ ∧ Trace (M := M) R Γ := by
  obtain ⟨y⟩ := M.nonempty
  let f := fun _ : FreeVarId => y
  rw [← sat_at traceSentence f]
  exact hasTrace_sat_l Z Z ⟨Fin.elim0, f⟩

/-- Add one sentence to ZFC + a proper class of Woodin cardinals. -/
def withWoodins (s : Sentence) : YesMetaZFC.SetTheory.Theory :=
  fun p => ZFC p ∨ p = Axioms.woodin_proper ∨ p = s

theorem withWoodins_iff {s : Sentence} :
    M.Models (withWoodins s) ↔
      ∃ C : M.Models ZFC, Wd_proper_d (pairs C) ∧ M.SatisfiesSentence s := by
  constructor
  · intro h
    have C : M.Models ZFC := ⟨h.1,fun p hp => h.2 p (.inl hp)⟩
    exact ⟨C,(wd_proper_axiom_sat_l (pairs C) h.1).mp (h.2 _ (.inr (.inl rfl))),h.2 _ (.inr (.inr rfl))⟩
  · rintro ⟨C,pc,hs⟩
    refine ⟨C.1,?_⟩
    rintro p (hp|rfl|rfl)
    · exact C.2 p hp
    · exact (wd_proper_axiom_sat_l (pairs C) C.1).mpr pc
    · exact hs

/-- No standardness restriction is allowed on the countable models. -/
theorem withWoodins_derive {s t : Sentence}
    (h : ∀ (A : Structure.{0}) (C : A.Models ZFC),
      (∃ f : Nat → A.Domain, Function.Surjective f) → Wd_proper_d (pairs C) →
      A.SatisfiesSentence s → A.SatisfiesSentence t) :
    Derives (withWoodins s) t := by
  apply FirstOrderSemantics.complete_l (complete_ext (.inl (.zf .extensionality)))
  intro V cv
  obtain ⟨a⟩ := V.nonempty
  let ρ : Env V 0 := ⟨Fin.elim0,fun _ => a⟩
  obtain ⟨A,_,th,_,_,cnt⟩ := FirstOrderSemantics.countable_env_l V cv.1 ρ
  obtain ⟨ca,pc,hs⟩ := withWoodins_iff.mp ((th (withWoodins s)).mpr cv)
  let T : YesMetaZFC.SetTheory.Theory := fun p => p = t
  have mt : A.Models T := ⟨ca.1, fun _ eq => Eq.mpr (congrArg A.SatisfiesSentence eq) (h A ca cnt pc hs)⟩
  exact ((th T).mp mt).2 _ rfl

/-- Unconditional in Lean: ZFC + proper Woodins + the trace equality
proves that some real is absent from every HOD of a UB-generated L(A,ℝ). -/
theorem trace_derives_failure :
    Derives (withWoodins traceSentence) (negative pointwiseSentence) := by
  apply withWoodins_derive
  intro A C cnt pc ht
  obtain ⟨w,R,Γ,real,good,trace⟩ := (satisfies_trace (ZFC.models_zf_l C)).mp ht
  obtain ⟨x,hx,miss⟩ := Wadge.trace_uncaptured C cnt pc real good trace
  exact satisfies_negative.mpr (fun hp => miss ((sat_pointwise _ real good).mp hp x hx))

theorem uncaptured_of_trace {w R Γ : M.Domain} (C : M.Models ZFC)
    (pc : Wd_proper_d (pairs C)) (real : Baire_d (pairs C) w R)
    (good : TopGamma (M := M) w R Γ) (trace : Trace (M := M) R Γ) :
    ∃ x, M.mem x R ∧ ¬ RealCapture (ZFC.models_zf_l C) R Γ x := by
  have tr := (satisfies_trace (ZFC.models_zf_l C)).mpr ⟨w,R,Γ,real,good,trace⟩
  have bad := satisfies_negative.mp (FirstOrderSemantics.sound_l
    (withWoodins_iff.mpr ⟨C,pc,tr⟩) trace_derives_failure)
  apply Classical.byContradiction
  intro h
  exact bad ((sat_pointwise _ real good).mpr
    (fun x hx => Classical.byContradiction (fun miss => h ⟨x,hx,miss⟩)))

/-- Conditional object-language §3.7: the first-order derivation still needs
the five inputs of `NativeInputs`. No V = Ultimate-L assumption is made. -/
theorem trace_derivation (hyp : NativeInputs.{0}) :
    Derives (withWoodins supercompactSentence) traceSentence := by
  apply withWoodins_derive
  intro A C cnt pc hs
  obtain ⟨δ,sc⟩ := (satisfies_supercompact C).mp hs
  obtain ⟨w,R,Γ,hr,hg⟩ := topGround (ZFC.models_zf_l C)
  let c : Context.{0} := ⟨A,C,cnt,w,δ,hr.1,sc,pc⟩
  exact (satisfies_trace (ZFC.models_zf_l C)).mpr ⟨w,R,Γ,hr,hg,countable_trace c hyp hr hg⟩

theorem failure_derivation (hyp : NativeInputs.{0}) :
    Derives (withWoodins supercompactSentence) (negative pointwiseSentence) := by
  apply withWoodins_derive
  intro A C _ pc sc
  have tr := FirstOrderSemantics.sound_l (withWoodins_iff.mpr ⟨C,pc,sc⟩) (trace_derivation hyp)
  exact FirstOrderSemantics.sound_l (withWoodins_iff.mpr ⟨C,pc,tr⟩) trace_derives_failure

end UltimateL.Intro
