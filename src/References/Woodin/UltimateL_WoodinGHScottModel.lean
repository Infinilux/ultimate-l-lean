import UltimateL_WoodinGHAlmostLos

/-! ZF and elementarity of the ordinary quotient under almost-everywhere
choice. Follows the quotient interface in NormalUltrapowerLos. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {κ U : M.Domain} (choice : GhAlmostChoice Z κ U)
    (ultra : Maximal_d (ℳ := M) κ U)
local_alias "N" => nu_structure_l J (And.left ultra) Z
include choice ultra

theorem gh_nu_los {n : Nat} (φ : Formula 0 n) (hφ : φ.FreeClosed)
    (r : Fin n → Nu_rep_m J κ) (ρ : Env (N) n)
    (values : ∀ i, ρ.bound i = nu_class_l J ultra.1 (r i)) (o : M.Domain) :
    Definitional.Semantics.satisfies Semantics.interpretation ρ φ ↔ Nu_holds_d Z (fun A => M.mem A U) φ r o :=
  gh_nu_los_rep Z choice ultra (nu_class_l J ultra.1)
    (fun a => Quotient.exists_rep a) (fun _ _ => Iff.rfl) φ hφ r ρ values o


theorem gh_nu_extensional : Extensional (N) := by
  refine ⟨fun q p same => ?_⟩
  induction q using Quotient.inductionOn with
  | h s =>
    induction p using Quotient.inductionOn with
    | h t =>
      obtain ⟨o⟩ := M.nonempty
      let r : Fin 2 → Nu_rep_m J κ := Fin.cases s (Fin.cases t Fin.elim0)
      let ρ : Env (N) 2 := ⟨fun i => nu_class_l J ultra.1 (r i), fun _ => nu_class_l J ultra.1 s⟩
      let φ : Formula 0 2 := st_eq_m (.bound 0) (.bound 1)
      have raw : Definitional.Semantics.satisfies Semantics.interpretation ρ φ :=
        (source_core_sat_l (Formula.extensionalEq (.bound 0) (.bound 1)) ρ).mpr same
      have holds := (gh_nu_los Z choice ultra φ (st_eq_closed_l _ _ rfl rfl) r ρ
        (fun _ => rfl) o).mp raw
      obtain_dep ⟨a, ha, truth⟩ := holds
      refine_balance [Quotient.sound]
      refine ⟨a, ha, fun z hz => ?_⟩
      obtain_dep ⟨w, hw, h⟩ := truth z hz
      exact ⟨w 0, w 1, hw 0, hw 1, (st_eq_sat_l Z.1 (⟨w, fun _ => o⟩ : Env M 2) (.bound 0) (.bound 1)).mp h⟩


theorem gh_nu_zf : (N).Models ZF := by
  refine ⟨gh_nu_extensional Z choice ultra, ?_⟩
  intro sentence hs free
  obtain ⟨o⟩ := M.nonempty
  let r : Fin 0 → Nu_rep_m J κ := Fin.elim0
  let ρ : Env (N) 0 := ⟨Fin.elim0, free⟩
  let φ := source_core_l sentence.formula
  have hφ := source_core_closed_l sentence.formula sentence.freeClosed
  have ground : Definitional.Semantics.satisfies Semantics.interpretation
      (⟨Fin.elim0, fun _ => o⟩ : Env M 0) φ :=
    (source_core_sat_l sentence.formula _).mpr (Z.2 sentence hs (fun _ => o))
  have holds : Nu_holds_d Z (fun A => M.mem A U) φ r o :=
    ⟨κ, ultra.1.2.1, fun _ _ => ⟨Fin.elim0, fun i => Fin.elim0 i, ground⟩⟩
  exact (source_core_sat_l sentence.formula ρ).mp
    ((gh_nu_los Z choice ultra φ hφ r ρ (fun i => Fin.elim0 i) o).mpr holds)


theorem gh_nu_elementary {n : Nat} (φ : Formula 0 n) (hφ : φ.FreeClosed)
    (ρ : Env M n) (η : Env (N) n)
    (images : ∀ i, Nu_image_d J ultra.1 (ρ.bound i) (η.bound i)) :
    Definitional.Semantics.satisfies Semantics.interpretation η φ ↔
      Definitional.Semantics.satisfies Semantics.interpretation ρ φ := by
  obtain_dep ⟨r, hr⟩ := wt_collect_l (α := Nu_rep_m J κ)
    (P := fun i r => Nu_const_d J (ρ.bound i) r ∧ nu_class_l J ultra.1 r = η.bound i) images
  obtain ⟨o⟩ := M.nonempty
  apply (gh_nu_los Z choice ultra φ hφ r η (fun i => (hr i).2.symm) o).trans
  constructor
  · rintro ⟨a, ha, truth⟩
    obtain_dep ⟨z, hz⟩ := ultra.2.1 a ha
    obtain_dep ⟨w, hw, ht⟩ := truth z hz
    have same : w = ρ.bound := funext fun i =>
      (r i).function.2 z (w i) (ρ.bound i) (hw i) ((hr i).1 z (ultra.1.1 a ha z hz))
    balance [Iff.mp, pure_closed_env_l]
  · intro ht
    exact ⟨κ, ultra.1.2.1, fun z hz => ⟨ρ.bound,
      fun i => (hr i).1 z hz,
      (pure_closed_env_l φ hφ (ρ := (⟨ρ.bound, fun _ => o⟩ : Env M n)) (η := ρ) rfl).mpr ht⟩⟩


theorem gh_nu_project {n} (φ : Formula 1 n) (hφ : φ.FreeClosed)
    (ρ : Env M n) (η : Env (N) n)
    (images : ∀ i, Nu_image_d J ultra.1 (ρ.bound i) (η.bound i)) :
    Formula.satisfies η φ ↔ Formula.satisfies ρ φ :=
  (source_core_sat_l φ η).symm.trans
    ((gh_nu_elementary Z choice ultra (source_core_l φ)
      (source_core_closed_l φ hφ) ρ η images).trans (source_core_sat_l φ ρ))
#print axioms gh_nu_los
#print axioms gh_nu_extensional
#print axioms gh_nu_zf
#print axioms gh_nu_elementary
#print axioms gh_nu_project
end UltimateL.Intro.RankMarker
