import YesMetaZFC.SetTheory.Definitional.Project.ClosedEnv
import YesMetaZFC.Model.SetTheory.ProjectReflection
import YesMetaZFC.Model.SetTheory.ProjectEmbedding

/-! # Externally well-founded countable hulls with specified parameters -/
namespace UltimateL.Sealing
open YesMetaZFC.SetTheory
open Definitional.Project FirstOrderSemantics

universe u
variable {D : Structure.{u}}

/-- The downward Löwenheim–Skolem hull with the actual elementary map.
Only the restriction of the old membership relation is used to show
external well-foundedness; no correctness of the model is inferred. -/
theorem wf_hull (C : D.Models ZFC) (wf : WellFounded D.mem)
    (n : Nat) (v : Fin n → D.Domain) :
    ∃ N : Structure.{u}, ∃ _CN : N.Models ZFC, WellFounded N.mem ∧
      (∃ enum : Nat → N.Domain, Function.Surjective enum) ∧
      ∃ i : N.Domain → D.Domain, Pe_d (M:=N) (N:=D) i ∧
        ∃ w : Fin n → N.Domain, ∀ j, i (w j) = v j := by
  obtain ⟨A,el,inside,ext,enum,onto⟩ := countable_parameters_l D C.1 v
  let N := reduct A.structure_m
  let e : N.Domain → D.Domain := Subtype.val
  refine ⟨N,(submodel_models_l A el C.1 ZFC).mpr C,?_,⟨enum,onto⟩,e,?_,
    fun j => ⟨v j,inside j⟩,fun _ => rfl⟩
  · exact InvImage.wf e wf
  · intro k φ hc ρ
    exact submodel_formula_l A el C.1 ext φ hc ρ

/-- Simultaneous reflection of every free-closed formula evaluated
at a fixed finite list of parameters, preserving external well-foundedness. -/
theorem wf_env (C : D.Models ZFC) (wf : WellFounded D.mem) {n : Nat}
    (ρ : Env D n) :
    ∃ N : Structure.{u}, N.Models ZFC ∧ WellFounded N.mem ∧
      (∃ enum : Nat → N.Domain, Function.Surjective enum) ∧
      ∃ η : Env N n, ∀ φ : Formula 1 n, φ.FreeClosed →
        (Formula.satisfies ρ φ ↔ Formula.satisfies η φ) := by
  obtain ⟨N,CN,h,cnt,e,el,v,hv⟩ := wf_hull C wf n ρ.bound
  obtain ⟨a⟩ := N.nonempty
  let η : Env N n := ⟨v,fun _ => a⟩
  refine ⟨N,CN,h,cnt,η,fun φ hc => ?_⟩
  exact (Formula.closed_env_l φ hc (η := image_env_l e η) (funext hv).symm).trans
    (el φ hc η).symm

end UltimateL.Sealing

