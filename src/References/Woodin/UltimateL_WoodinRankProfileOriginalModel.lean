import UltimateL_Intro_NestedJensen

/-! The original model in a larger same-real trace model is literally
the same relative Jensen class on the same seed. This checks an input
to the existing one-sign return, not the return or any label bound. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)

/-- Rebuild the original transitive seed inside the outer trace.
The two presentations of the original inner model agree on each
underlying set, on the common reals, and on all membership edges. -/
theorem gh_rank_profile_same_original_model {A R S Γ T : M.Domain}
    (small : Seed (M:=M) A R S) (big : Seed (M:=M) Γ R T)
    (aD : La_d T A) :
    let N := relativeModel Z S
    let D := relativeModel Z T
    let WD := la_model_zf_l T Z big.transitive
    ∃ U : D.Domain, U.val=S ∧
      ∃ native : Seed (M:=D) (⟨A,aD⟩ : D.Domain) (big.real Z) U,
        ∃ f : N.Domain → (relativeModel WD U).Domain,
          (Function.Injective f ∧ Function.Surjective f) ∧ (∀ x, (f x).val.val=x.val) ∧ f (small.real Z)=native.real WD ∧
          ∀ x y, (relativeModel WD U).mem (f x) (f y) ↔ N.mem x y := by
  intro N D WD
  let inc : D.Domain → M.Domain := Subtype.val
  have inner : Im_d inc := la_inner_l Z big.transitive
  obtain ⟨U,native⟩ := seed_exists WD (⟨A,aD⟩ : D.Domain) (big.real Z)
  have seedEq : S=U.val := small.unique Z (Seed.image Z WD inner native)
  have eq (y : M.Domain) : La_d S y ↔ La_d (inc U) y := by rw [show inc U = S from seedEq.symm]
  obtain ⟨map,classMap,read⟩ := nested_jensen Z WD inner small.transitive U eq
  have mem_iff (y : D.Domain) : Member (M:=D) jensenClass U y ↔ La_d U y := by
    simp only [Member,jensenClass,schema_eval,la_sat_l (ZF.modelsKP WD)]
    rfl
  let g : N.Domain → (relativeModel WD U).Domain := fun x =>
    ⟨map x,(mem_iff (map x)).mp ((classMap.3 (map x)).mpr ⟨x,rfl⟩)⟩
  have gi : Function.Injective g := fun _ _ h => classMap.1 (congrArg Subtype.val h)
  have gs : Function.Surjective g := by
    intro y
    obtain ⟨x,e⟩ := (classMap.3 y.val).mp ((mem_iff y.val).mpr y.property)
    exact ⟨x,Subtype.ext e⟩
  let f := g
  have values (x : N.Domain) : (f x).val.val=x.val := read x
  refine ⟨U,seedEq.symm,native,f,⟨gi,gs⟩,values,Subtype.ext (Subtype.ext (values _)),?_⟩
  intro x y
  change M.mem (f x).val.val (f y).val.val ↔ M.mem x.val y.val
  rw [values x,values y]

#print axioms gh_rank_profile_same_original_model
end UltimateL.Intro.RankMarker

