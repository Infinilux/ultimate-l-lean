import UltimateL_WoodinIssue30SpanForward
/-!
# Issue 30: repeat one actual right-side position

Take canonical names once, based at p. The truth lemma and
directedness give q below p. A later generic containing q contains
both old conditions, so no countability or new choice of names is
needed in this step.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.RankMarker
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)


variable (m : UnarySchema 3) (a : UnarySchema 2)

noncomputable def issue30RepeatSchema : UnarySchema 4 :=
  ⟨Definitional.ClosedFormula.of_open
    (issue30Position_m m a (.bound 1) .newest (.bound 2) (.bound 3) (.bound 4))
    (issue30Position_m_freeClosed _ _ _ _ _ _ _ rfl rfl rfl rfl rfl)⟩

theorem issue30_repeat_position {P V p S R ξ D : M.Domain}
    (O : Cond_order_d M P V P)
    {G : M.Domain → Prop} (gen : Generic_d M P V P G) (gp : G p)
    (k : M.Domain → (extension_l M Z P V P G).Domain)
    (kg : ∀ i, Gval_d M P V P G i (k i)) {H}
    (read : ∀ t, (extension_l M Z P V P G).mem t H ↔ ∃ r, G r ∧ k r = t)
    (pos : Issue30Position m a (k S) H (k R) (k ξ) (k D)) :
    ∃ q, G q ∧ Entry_d M q p V ∧ ∀ F, ∀ _fg : Generic_d M P V P F, F q →
      let E := extension_l M Z P V P F
      ∀ u : M.Domain → E.Domain, (∀ i, Gval_d M P V P F i (u i)) →
      ∀ J, (∀ t, E.mem t J ↔ ∃ r, F r ∧ u r = t) →
        Issue30Position m a (u S) J (u R) (u ξ) (u D) := by
  let φ := issue30RepeatSchema m a
  let b : Env M 4 := ⟨fun i => [S,R,ξ,D].get i,fun _ => S⟩
  have hit : φ.denote (image_env_l k b) H := by
    simp only [φ,issue30RepeatSchema,schema_eval,issue30Position_sat_l m a (preserves_zf_l O Z gen).1]
    exact pos
  have hp := (gen.proper p gp).1
  obtain ⟨t,ν,old⟩ := issue30_names Z b hp
  have vals := issue30_names_value Z old O gen gp k kg H read
  obtain ⟨r,gr,force⟩ := (forcing_closed_truth_l Z O gen _ φ.code.closed _ _ vals).mpr
    ((UnarySchema.denote_iff φ _ _).mp hit)
  obtain ⟨q,gq,qp,qr⟩ := gen.directed p r gp gr
  refine ⟨q,gq,qp,?_⟩
  intro F fg fq E u ug J value
  have env := issue30_names_value Z old O fg (fg.upward q p fq hp qp) u ug J value
  have yes := (UnarySchema.denote_iff φ _ _).mpr
    ((forcing_closed_truth_l Z O fg _ φ.code.closed _ _ env).mp
      ⟨r,fg.upward q r fq (gen.proper _ gr).1 qr,force⟩)
  simp only [φ,issue30RepeatSchema,schema_eval,issue30Position_sat_l m a (preserves_zf_l O Z fg).1] at yes
  exact yes

#print axioms issue30_repeat_position
end UltimateL.Intro.WeakCollapse
