import ColumnSolovayEmptySeed
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
namespace EmptyBasis
variable {M : Structure.{0}}
noncomputable def noEarlier (ψ : Rt_form_m 3) : Formula 1 7 := .forallE (.neg (level ψ))
theorem noEarlier_closed (ψ : Rt_form_m 3) : (noEarlier ψ).FreeClosed := level_closed ψ
theorem noEarlier_native (ψ : Rt_form_m 3) (s : M.Domain) (ρ : Env M 6) :
    Formula.satisfies (levelEnv s ρ) (noEarlier ψ) ↔
      ∀ a, Formula.satisfies ((levelEnv s ρ).push a) (KP.ord0_m .newest) →
        ∀ V, Relative.Ja_value_d s a V → ¬ Local ψ s V ρ := by
  rw [noEarlier,Formula.satisfies_forall_iff]
  simp only [Formula.satisfies_neg_iff,level_read]
  constructor
  · exact fun h a oa V jv lv => h a ⟨oa,V,jv,lv⟩
  · rintro h a ⟨oa,V,jv,lv⟩
    exact h a oa V jv lv
#print axioms noEarlier_native
end EmptyBasis
end UltimateL.Intro.RankMarker
