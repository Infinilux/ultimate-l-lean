import UltimateL_Intro_Baire
import UltimateL_Intro_Inclusion
import YesMetaZFC.SetTheory.InnerModel.HOD.BracketChoice
import YesMetaZFC.SetTheory.InnerModel.HOD.Choice
import YesMetaZFC.SetTheory.Definitional.Project.Hierarchy.Levy

/-!
# Poveda, Definition 3.6

L(A,ℝ) is the relative Jensen hierarchy over the transitive closure of the
pair {A,ℝ} (including the pair), as in the trace computation of §3.7.
HOD is evaluated **in this inner model**, not in the ambient universe.
The second clause is a schema indexed by standard closed Σ₂ formulas.
-/

namespace UltimateL.Intro
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive LargeCardinal
universe u
variable {M : Structure.{u}}

/-- Transfer the full ZFC theorem for HOD[α] to unparameterized HOD via
the equality of their domains, using an internal ordinal α. -/
theorem hod_zfc (Z : M.Models ZF) : (hod_model_l Z).Models ZFC := by
  obtain ⟨w, hw⟩ := ZF.exists_omega Z
  have eq : Hb_d (M := M) w = Hod_d (M := M) :=
    funext fun _ => propext (hb_ordinal_parameter_l Z (hw.isOrdinal (ZF.modelsKP Z)))
  have lift (P Q : M.Domain → Prop) (hp : Nonempty {x // P x}) (hq : Nonempty {x // Q x})
      (h : P = Q) :
      ({ Domain := {x // P x}, nonempty := hp, mem := fun x y => M.mem x.val y.val } : Structure) =
      { Domain := {x // Q x}, nonempty := hq, mem := fun x y => M.mem x.val y.val } := by
    cases h; rfl
  have he : hb_model_l Z w = hod_model_l Z :=
    lift _ _ (hb_model_l Z w).nonempty (hod_model_l Z).nonempty eq
  exact he ▸ hb_model_zfc_l Z w

/-- Both parameters are members of the seed. -/
def Seed (A R S : M.Domain) : Prop := ∃ p, Pair_d M p A R ∧ Tc_d (M := M) p S

theorem seed_exists (Z : M.Models ZF) (A R : M.Domain) : ∃ S, Seed (M := M) A R S := by
  obtain ⟨p, hp⟩ := KP.exists_pair (ZF.modelsKP Z) A R
  obtain ⟨S, hs⟩ := ZF.tc_exists_l (kp_pair_l (ZF.modelsKP Z)) Z p
  exact ⟨S, p, hp, hs⟩

theorem Seed.unique (Z : M.Models ZF) {A R S S' : M.Domain}
    (h : Seed (M := M) A R S) (k : Seed (M := M) A R S') : S = S' := by
  obtain ⟨p, hp, hs⟩ := h
  obtain ⟨q, hq, ht⟩ := k
  have eq := Z.1.eq_of_same_members p q (fun x => (hp x).trans (hq x).symm)
  subst q
  exact tc_unique_l Z.1 hs ht

theorem Seed.transitive {A R S : M.Domain} (h : Seed (M := M) A R S) :
    M.TransitiveSet S := h.elim fun _ hp => hp.2.1

noncomputable abbrev relativeModel (Z : M.Models ZF) (S : M.Domain) :=
  la_model_l S (ZF.models_kpi_l Z)

noncomputable abbrev relativeHOD (Z : M.Models ZF) {S : M.Domain} (hs : M.TransitiveSet S) :=
  hod_model_l (la_model_zf_l S Z hs)

theorem relativeHOD_zfc (Z : M.Models ZF) {S : M.Domain} (hs : M.TransitiveSet S) :
    (relativeHOD Z hs).Models ZFC := hod_zfc (la_model_zf_l S Z hs)

/-- The actual relative HOD is a transitive inner model of the ambient
structure, including all its ordinals. -/
theorem relativeHOD_inner (Z : M.Models ZF) {S : M.Domain} (hs : M.TransitiveSet S) :
    Im_d (M := M) (N := relativeHOD Z hs) (fun x => x.val.val) := by
  let W := la_model_zf_l S Z hs
  have j : Im_d (M := relativeModel Z S) (N := hod_model_l W) Subtype.val :=
    ⟨fun _ _ eq => Subtype.ext eq, fun a y =>
      ⟨fun h => ⟨⟨y, hod_transitive_l a.property h⟩, h, rfl⟩,
        fun ⟨_, h, eq⟩ => eq ▸ h⟩,
      fun α ha => ⟨⟨α, hod_ordinal_l W ha⟩, rfl⟩⟩
  exact (la_inner_l Z hs).comp_l j (ZF.modelsKP W) (ZF.modelsKP Z)

/-- Capture in a single HOD for one sentence. Both the seed and the
witness A are chosen *after* the sentence φ. -/
def Captured (Z : M.Models ZF) (w R : M.Domain) (φ : Sentence) : Prop :=
  ∃ A, M.MemberSubset A R ∧ UniversalBaire (M := M) w R A ∧
    ∃ S, ∃ h : Seed (M := M) A R S, (relativeHOD Z h.transitive).SatisfiesSentence φ

def Reflection (Z : M.Models ZF) : Prop :=
  ∀ φ : Sentence, Formula.IsSigma2 φ.formula → M.SatisfiesSentence φ →
    ∃ w R, Baire_d (kp_pair_l (ZF.modelsKP Z)) w R ∧ Captured Z w R φ

/-- Definition 3.6 interpreted in arbitrary models of ZF. -/
def Ultimate (Z : M.Models ZF) : Prop :=
  M.SatisfiesSentence Axioms.woodin_proper ∧ Reflection Z

theorem Ultimate.woodins {Z : M.Models ZF} (h : Ultimate Z) :
    Wd_proper_d (kp_pair_l (ZF.modelsKP Z)) := (wd_proper_axiom_sat_l _ Z.1).mp h.1

theorem Ultimate.reflect {Z : M.Models ZF} (h : Ultimate Z) {w R Γ : M.Domain}
    (reals : Baire_d (kp_pair_l (ZF.modelsKP Z)) w R) (good : TopGamma (M := M) w R Γ)
    {φ : Sentence} (lev : Formula.IsSigma2 φ.formula) (sat : M.SatisfiesSentence φ) :
    ∃ A, M.mem A Γ ∧ ∃ S, ∃ hs : Seed (M := M) A R S,
      (relativeHOD Z hs.transitive).SatisfiesSentence φ := by
  obtain ⟨v, R', space, A, sub, ub, rest⟩ := h.2 φ lev sat
  obtain rfl := reals.1.eq_l Z.1 space.1
  obtain rfl := baire_unique_l _ Z.1 reals space
  exact ⟨A, (good _).mpr ⟨sub, ub⟩, rest⟩

end UltimateL.Intro
