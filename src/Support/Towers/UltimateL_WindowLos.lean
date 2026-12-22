import YesMetaZFC.Model.Ultrapower
import YesMetaZFC.SetTheory.Filter.Tarski
import YesMetaZFC.Model.SetTheory.ProjectEmbedding
import YesMetaZFC.Model.SetTheory.ProjectReflection
import YesMetaZFC.Model.SetTheory.LevyReflection

/-! # Finite-formula ultrapowers

The filter contains every cone of lists containing a given closed
formula. Only standard finite lists of actual formulas are used.
This is an external logical construction, not an extra axiom in
the ground set-theoretic model. -/
namespace UltimateL.Window
open YesMetaZFC YesMetaZFC.SetTheory
open Definitional.Project FirstOrderSemantics
open YesMetaZFC.Logic.FirstOrder.ReducedProduct (witness_of_choice_m los_m projection_m quotient_m product_m)
open YesMetaZFC.Logic.FirstOrder.Ultrapower
open YesMetaZFC.Model
universe u


abbrev Index := List Lr_formula

theorem fine_ultrafilter :
    ∃ U : Filter Index, U.IsUltrafilter ∧ ∀ q, U.sets (fun i => q ∈ i) := by
  let F : Filter Index := {
    sets := fun P => ∃ n, ∀ i : Index, n ⊆ i → P i
    univ_mem := ⟨[], fun _ _ => trivial⟩
    upward := fun {_ _} ⟨n,h⟩ sub => ⟨n, fun i hi => sub (h i hi)⟩
    inter_mem := fun {_ _} ⟨n,h⟩ ⟨m,g⟩ => ⟨n ++ m, fun i hi =>
      ⟨h i (fun _ hb => hi (List.mem_append.mpr (.inl hb))),
       g i (fun _ hb => hi (List.mem_append.mpr (.inr hb)))⟩⟩ }
  have proper : F.Proper := fun ⟨n,h⟩ => h n (fun _ => id)
  obtain ⟨U,u,ext⟩ := Filter.tarski_filter_extension_l F proper
  exact ⟨U,u, fun q => ext _ ⟨[q], fun _ hi => hi (List.mem_cons_self ..)⟩⟩

variable (M : Structure.{u}) (U : Filter Index)
noncomputable abbrev power : Structure.{u} := reduct (structure_m (model_l M) U)
noncomputable abbrev ofSeq (x : Index → M.Domain) : (power M U).Domain :=
  Germ_l.class_l U x
noncomputable abbrev diag (x : M.Domain) := ofSeq M U (fun _ => x)

theorem witness : Witness_m (model_l M) U :=
  witness_of_choice_m _ _ (fun _ _ h => Classical.axiomOfChoice h) _

variable {M U} (u : U.IsUltrafilter)
include u
theorem models (C : M.Models ZFC) : (power M U).Models ZFC := by

  have ext : Extensional (power M U) := by
    apply (extensional_iff_l (M:=structure_m (model_l M) U)).mp
    have h := diagonal_elementary_m (model_l M) U u (witness M U) (fo_sentence SetTheory.Axioms.extensionality) Logic.FirstOrder.Env.empty
    rw [Logic.FirstOrder.Env.map_empty] at h
    exact h.mp ((extensional_iff_l (M:=model_l M)).mpr C.1)
  exact (models_iff (ℳ:=structure_m (model_l M) U) ext ZFC).mp
    ((models_iff_m (model_l M) U u (witness M U) (fo_theory ZFC)).mpr
      ((models_iff (ℳ:=model_l M) C.1 ZFC).mpr C))

omit u in
theorem translate {A B : Logic.FirstOrder.Structure.{0,0,0,u} ℒ}
    (j : (s : (ℒ).SortSymbol) → A.Carrier s → B.Carrier s)
    (e : Extensional (reduct B)) {n : Nat} (φ : Formula 1 n) (h : φ.FreeClosed)
    (ρ : Env (reduct A) n) :
    Logic.FirstOrder.Formula.satisfies ((native_env_l ρ).map j) (fo_formula φ h) ↔
    Formula.satisfies (image_env_l (M:=reduct A) (N:=reduct B) (j .set) ρ) φ := by
  have t := formula_correct e φ h ((native_env_l (ℳ:=A) ρ).map j) (fun i => j .set (ρ.free i))
  have he : projectEnv ((native_env_l (ℳ:=A) ρ).map j) (fun i => j .set (ρ.free i)) =
      image_env_l (M:=reduct A) (N:=reduct B) (j .set) ρ := by
    exact congrArg (fun b => (⟨b, fun i => j .set (ρ.free i)⟩ : Env (reduct B) n))
      (funext (fun i => congrArg (j .set) (native_bound_l (ℳ := A) ρ.bound i)))
  rw [he] at t
  exact t

theorem los (C : M.Models ZFC) {n : Nat} (φ : Formula 1 n) (h : φ.FreeClosed) (ρ : Index → Env M n) :
    Formula.satisfies (ℳ:=power M U)
      ⟨fun x => ofSeq M U (fun i => (ρ i).bound x), fun x => ofSeq M U (fun i => (ρ i).free x)⟩ φ ↔
    U.sets (fun i => Formula.satisfies (ρ i) φ) := by
  let F := fun _ : Index => model_l M
  let ne := nonempty_m (I:=Index) (model_l M)
  let A := product_m F ne
  let r : Env (reduct A) n := ⟨fun x i => (ρ i).bound x, fun x i => (ρ i).free x⟩
  have l := los_m F U ne u (witness M U) (fo_formula φ h) (native_env_l (ℳ:=A) r)
  refine (translate (quotient_m F U ne).map (models u C).1 φ h r).symm.trans (l.trans ?_)
  exact U.congr_l (U.upward U.univ_mem (fun i _ =>
    translate (projection_m F ne i).map C.1 φ h r))

theorem elementary (C : M.Models ZFC) : Pe_d (M:=M) (N:=power M U) (diag M U) := by
  intro n φ h ρ
  exact ((los u C φ h (fun _ => ρ)).trans (U.const_iff_l u.1 _)).symm

end UltimateL.Window
