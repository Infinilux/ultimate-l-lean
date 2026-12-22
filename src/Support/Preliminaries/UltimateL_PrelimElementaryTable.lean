import UltimateL_PrelimChart
import UltimateL_PrelimTransfer
namespace UltimateL.Prelim
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Stationary
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.Model.Forcing.Internal
universe u v w
variable {E : Structure.{u}} {M : Structure.{u}} {N : Structure.{v}} {D : Structure.{w}}

section
variable (Z : M.Models ZF) (k : Bool)
set_predicate chartTable_d / chartTable_m (X P J W Q T) in M using Z, Z.1 :=
 ⟪(∀ w, w ∈ W ↔ (∃ f ∈ J, ∃ g ∈ J, KPair_d(w,f,g))) ∧
   Formula.satisfies_isPowerSet_iff(Q,P) ∧ Fn0_d(W,Q,T) ∧
   ∀ w D, Rd_entry_d(w,D,T) → fe_table_value_sat_l[k] (X,P,w,D)⟫
end

/-- The ground comparison table, not just its pointwise traces, pulls back
    under an elementary embedding. -/
theorem elementary_table (Z : M.Models ZF) (Y : N.Models ZF)
    (j : M.Domain → N.Domain) (el : Pe_d (M:=M) (N:=N) j)
    {X P W Q T} (table : Fe_table_d false (j X) (j P) (j X) (j W) (j Q) (j T)) :
    Fe_table_d false X P X W Q T := by
  let ρ : Env M 5 := ⟨fun i => [X,P,W,Q,T].get i,fun _ => X⟩
  exact (chartTable_sat_l Z false ρ (.bound 0) (.bound 1) (.bound 0) (.bound 2)
    (.bound 3) (.bound 4)).mp
    ((el _ (chartTable_m_freeClosed false _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl) ρ).mpr
      ((chartTable_sat_l Y false (image_env_l j ρ) (.bound 0) (.bound 1) (.bound 0)
        (.bound 2) (.bound 3) (.bound 4)).mpr table))

end UltimateL.Prelim
