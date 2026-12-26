import UltimateL_WoodinSteelSharpTraceLos
/-! Whole-source Łoś and elementarity without inner AC. Quotient and constant
class constructors are those of pinned YesMetaZFC. Extensionality and the
closed-formula constant embedding adapt its NormalUltrapowerExternal from
ZFC to the external-trace witness theorem, not an assumption of Łoś. -/
namespace UltimateL.Intro.RankMarker.SteelCaseTwo
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal
variable {M : Structure.{0}} (Z : M.Models ZF) {κ : M.Domain} {U : M.Domain → Prop}
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable (hU : Nu_filter_d κ U) (choice : TraceChoice Z κ U)
local_alias "N" => nu_pred_structure_l I hU Z
include choice in
theorem trace_los {n} (φ : Formula 0 n) (closed : φ.FreeClosed)
    (r : Fin n → Nu_rep_m I κ) (ρ : Env N n)
    (read : ∀ i, ρ.bound i = nu_pred_class_l I hU (r i)) (o : M.Domain) :
    Definitional.Semantics.satisfies Semantics.interpretation ρ φ ↔ Nu_holds_d Z U φ r o :=
  trace_nu_los_rep Z choice hU (nu_pred_class_l I hU)
    (fun q => Quotient.exists_rep q) (fun _ _ => Iff.rfl) φ closed r ρ read o
include choice
theorem trace_models_zf : (N).Models ZF := by
  refine ⟨⟨?_⟩,?_⟩
  · intro a b same
    induction a using Quotient.inductionOn with
    | h f =>
      induction b using Quotient.inductionOn with
      | h g =>
        obtain ⟨o⟩ := M.nonempty
        let r : Fin 2 → Nu_rep_m I κ := Fin.cases f (fun _ => g)
        let ρ : Env N 2 := ⟨fun i => nu_pred_class_l I hU (r i),fun _ => nu_pred_class_l I hU f⟩
        let φ : Formula 0 2 := st_eq_m (.bound 0) (.bound 1)
        have holds := (trace_los Z hU choice φ (st_eq_closed_l _ _ rfl rfl) r ρ (fun _ => rfl) o).mp
          ((source_core_sat_l (Formula.extensionalEq (.bound 0) (.bound 1)) ρ).mpr same)
        obtain_dep ⟨A,hA,truth⟩ := holds
        apply (nu_pred_class_eq_l I hU f g).mpr
        refine ⟨A,hA,fun i hi => ?_⟩
        obtain_dep ⟨w,hw,h⟩ := truth i hi
        exact ⟨w 0,w 1,hw 0,hw 1,(st_eq_sat_l Z.1 (⟨w,fun _ => o⟩ : Env M 2) (.bound 0) (.bound 1)).mp h⟩
  · intro s hs free
    obtain ⟨o⟩ := M.nonempty
    let r : Fin 0 → Nu_rep_m I κ := Fin.elim0
    let ρ : Env N 0 := ⟨Fin.elim0,free⟩
    let φ := source_core_l s.formula
    have ground := (source_core_sat_l s.formula (⟨Fin.elim0,fun _ => o⟩ : Env M 0)).mpr (Z.2 s hs (fun _ => o))
    have holds : Nu_holds_d Z U φ r o := ⟨κ,hU.top,fun _ _ => ⟨Fin.elim0,fun i => Fin.elim0 i,ground⟩⟩
    exact (source_core_sat_l s.formula ρ).mp ((trace_los Z hU choice φ
      (source_core_closed_l s.formula s.freeClosed) r ρ (fun i => Fin.elim0 i) o).mpr holds)

/-- 真实常值关系对全公式初等。 -/
theorem trace_elementary {n} (φ : Formula 1 n) (closed : φ.FreeClosed)
    (ρ : Env M n) (τ : Env N n) (images : ∀ i, Nu_pred_image_d I hU (ρ.bound i) (τ.bound i)) :
    Formula.satisfies τ φ ↔ Formula.satisfies ρ φ := by
  obtain_dep ⟨r,hr⟩ := wt_collect_l images
  obtain ⟨o⟩ := M.nonempty
  let ψ := source_core_l φ
  have core := source_core_closed_l φ closed
  refine (source_core_sat_l φ τ).symm.trans ((trace_los Z hU choice ψ core r τ (fun i => (hr i).2.symm) o).trans ?_)
  constructor
  · rintro ⟨A,hA,truth⟩
    obtain_dep ⟨i,hi⟩ := hU.proper A hA
    obtain_dep ⟨w,hw,yes⟩ := truth i hi
    have same : w = ρ.bound := funext fun j => (r j).function.2 i (w j) (ρ.bound j) (hw j)
      ((hr j).1 i (hU.bounds A hA i hi))
    subst w
    exact (source_core_sat_l φ ρ).mp
      ((pure_closed_env_l ψ core (ρ := (⟨ρ.bound,fun _ => o⟩ : Env M n)) (η := ρ) rfl).mp yes)
  · intro yes
    exact ⟨κ,hU.top,fun i hi => ⟨ρ.bound,fun j => (hr j).1 i hi,
      (pure_closed_env_l ψ core (ρ := (⟨ρ.bound,fun _ => o⟩ : Env M n)) (η := ρ) rfl).mpr
        ((source_core_sat_l φ ρ).mpr yes)⟩⟩

end UltimateL.Intro.RankMarker.SteelCaseTwo
