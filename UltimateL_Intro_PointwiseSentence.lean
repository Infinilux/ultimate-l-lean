import UltimateL_Intro_TraceCapture

/-!
# A single pure membership-language sentence for pointwise real capture

The external input quantifies over countable ZFC models, not just
countable transitive models. Completeness identifies its precise logical
strength with an ordinary derivability claim in ZFC + the Ultimate-L
scheme. The theorem is an equivalence, not a proof of that derivability.
-/

namespace UltimateL.Intro
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}


variable (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

set_predicate IsReal / isReal_m (x) in M using I :=
  ⟪∃ w R, baire_sat_l(w,R) ∧ x ∈ R⟫

noncomputable def readsHOD : Formula 1 2 :=
  rel jensenClass (hod_m (.newest : Term 1)) .newest (fun _ => .bound 1)

theorem readsHOD_closed : readsHOD.FreeClosed :=
  rel_closed jensenClass _ (hod_m_freeClosed _ rfl) _ _ rfl (fun _ => rfl)

noncomputable def pointwiseSentence : Sentence :=
  Sentence.ofFormula (.forallE (.imp (isReal_m .newest)
    (.existsE (.conj (reflectSeed_m.bind (fun _ => .newest)) readsHOD))))
    ⟨isReal_m_freeClosed _ rfl,
      (Definitional.Formula.freeClosed_bind_iff_of_closed _ (fun _ => rfl) _).mpr
        reflectSeed_m_freeClosed,readsHOD_closed⟩

theorem readsHOD_iff (f : FreeVarId → M.Domain) {S x : M.Domain} (hs : M.TransitiveSet S)
    (hx : La_d S x) :
    Formula.satisfies (((⟨Fin.elim0,f⟩ : Env M 0).push x).push S) readsHOD ↔
      ∃ z : (relativeHOD Z hs).Domain, z.val.val = x := by
  let y : (relativeModel Z S).Domain := ⟨x,hx⟩
  let η : Env (relativeModel Z S) 1 := ⟨fun _ => y,fun _ => y⟩
  have localRead := (jensen_class Z hs).rel_sat (hod_m (.newest : Term 1))
    (hod_m_freeClosed _ rfl) (.newest : Term 2) (fun _ => .bound 1)
    (((⟨Fin.elim0,f⟩ : Env M 0).push x).push S) η rfl (fun _ => rfl)
  refine localRead.trans ((hod_sat_l η .newest).trans ⟨fun h => ⟨⟨y,h⟩,rfl⟩,?_⟩)
  rintro ⟨z,eq⟩
  change Hod_d (M := relativeModel Z S) y
  exact (show z.val = y from Subtype.ext eq) ▸ z.property

theorem sat_pointwise {w R Γ : M.Domain} (reals : Baire_d I w R)
    (good : TopGamma (M := M) w R Γ) :
    M.SatisfiesSentence pointwiseSentence ↔
      ∀ x, M.mem x R → RealCapture Z R Γ x := by
  obtain ⟨a⟩ := M.nonempty
  let f := fun _ : FreeVarId => a
  rw [← sat_at pointwiseSentence f]
  simp only [pointwiseSentence,Sentence.ofFormula,Formula.satisfies_forall_iff,
    Formula.satisfies_imp_iff,isReal_sat_l Z Z.1]
  simp only [Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,Formula.satisfies_bind,reflectSeed_sat_l Z]
  constructor
  · intro h x hx
    obtain ⟨S,⟨v,r,A,p,hv,sub,ub,hp,tc⟩,read⟩ := h x ⟨w,R,reals,hx⟩
    obtain rfl := reals.1.eq_l Z.1 hv.1
    obtain rfl := baire_unique_l I Z.1 reals hv
    have s : Seed (M := M) A R S := ⟨p,hp,tc⟩
    exact ⟨A,S,(good A).mpr ⟨sub,ub⟩,s,
      (readsHOD_iff Z f (x := x) s.transitive
        (la_transitive_l S (ZF.models_kpi_l Z) s.transitive (s.contains_right Z) hx)).mp read⟩
  · rintro h x ⟨v,r,hv,hx⟩
    obtain rfl := reals.1.eq_l Z.1 hv.1
    obtain rfl := baire_unique_l I Z.1 reals hv
    obtain ⟨A,S,ha,s,cap⟩ := h x hx
    obtain ⟨sub,ub⟩ := (good A).mp ha
    obtain ⟨p,hp,tc⟩ := s
    exact ⟨S,⟨w,R,A,p,reals,sub,ub,hp,tc⟩,
      (readsHOD_iff Z f (x := x) tc.1
        (la_transitive_l S (ZF.models_kpi_l Z) tc.1
          ((show Seed (M := M) A R S from ⟨p,hp,tc⟩).contains_right Z) hx)).mpr cap⟩


/-- Useful for ambient theories presented by adding schemes to ZFC. -/
theorem complete_ext {T : YesMetaZFC.SetTheory.Theory} (h : T Axioms.extensionality) :
    Derives T Axioms.extensionality := by
  have p := YesMetaZFC.Logic.FirstOrder.Derives.theory_axiom
    (free := []) (Γ := []) (T := fo_theory T)
    (show fo_theory T (fo_sentence Axioms.extensionality) from
      ⟨_, h, rfl⟩)
  simpa [YesMetaZFC.Logic.FirstOrder.Formula.fromSentence,
    YesMetaZFC.Logic.FirstOrder.Renaming.emptyFree] using! p

/-- Syntactic strength of the remaining pointwise-capture input.
The forward direction uses elementary countable submodels and completeness;
the reverse uses soundness, even for externally ill-founded models. -/
theorem pointwise_iff_derives :
    WoodinPointwise ↔ Derives ultimateZFC pointwiseSentence := by
  constructor
  · intro cap
    apply FirstOrderSemantics.complete_l (complete_ext (.inl (.zf .extensionality)))
    intro V cv
    obtain ⟨a⟩ := V.nonempty
    let ρ : Env V 0 := ⟨Fin.elim0,fun _ => a⟩
    obtain ⟨A,_,th,_,_,cnt⟩ := FirstOrderSemantics.countable_env_l V cv.1 ρ
    obtain ⟨ca,u⟩ := models_ultimateZFC.mp ((th ultimateZFC).mpr cv)
    obtain ⟨w,R,Γ,hr,hg⟩ := topGround (ZFC.models_zf_l ca)
    have pw := (sat_pointwise _ hr hg).mpr (cap A ca cnt u hr hg)
    let T : YesMetaZFC.SetTheory.Theory := fun s => s = pointwiseSentence
    have mt : A.Models T := ⟨ca.1, by rintro _ rfl; exact pw⟩
    exact ((th T).mp mt).2 _ rfl
  · intro d V cv _ u w R Γ reals good
    exact (sat_pointwise _ reals good).mp (FirstOrderSemantics.sound_l
      (models_ultimateZFC.mpr ⟨cv,u⟩) d)

/-- In particular there is no standardness hypothesis on the target model. -/
theorem WoodinPointwise.all_models (cap : WoodinPointwise) (C : M.Models ZFC)
    (u : Ultimate (ZFC.models_zf_l C)) {w R Γ : M.Domain} (reals : Baire_d (pairs C) w R)
    (good : TopGamma (M := M) w R Γ) :
    ∀ x, M.mem x R → RealCapture (ZFC.models_zf_l C) R Γ x :=
  (sat_pointwise _ reals good).mp (FirstOrderSemantics.sound_l
     (models_ultimateZFC.mpr ⟨C,u⟩) (pointwise_iff_derives.mp cap))

end UltimateL.Intro
