import UltimateL_NamedDescent

/-! # A simultaneous countable hull for finitely many tower parameters -/
namespace UltimateL.CoveringInternal
open YesMetaZFC.SetTheory
open Definitional.Project FirstOrderSemantics

universe u
variable {D : Structure.{u}}


theorem finite_hull (C : D.Models ZFC)
    (n : Nat) (v : Fin n → D.Domain) :
    ∃ N : Structure.{u}, ∃ _CN : N.Models ZFC,
      (∃ enum : Nat → N.Domain, Function.Surjective enum) ∧
      ∃ i : N.Domain → D.Domain, Pe_d (M:=N) (N:=D) i ∧
        ∃ w : Fin n → N.Domain, ∀ j, i (w j) = v j := by
  obtain ⟨A,el,inside,ext,enum,onto⟩ := countable_parameters_l D C.1 v
  let N := reduct A.structure_m
  let e : N.Domain → D.Domain := Subtype.val
  refine ⟨N,(submodel_models_l A el C.1 ZFC).mpr C,⟨enum,onto⟩,e,?_,
    fun j => ⟨v j,inside j⟩,fun _ => rfl⟩
  · intro k φ hc ρ
    exact submodel_formula_l A el C.1 ext φ hc ρ

end UltimateL.CoveringInternal
