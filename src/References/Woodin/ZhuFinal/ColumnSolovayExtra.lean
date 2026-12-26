import ColumnSolovayEarlierSyntax

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
namespace EmptyBasis
variable {M : Structure.{0}}

/-- Slots [S,e,R,x,f,g,p,z]. These are names in the genuine chart,
not code names for parameters in a different structure. -/
noncomputable def extra (ψ : Rt_form_m 3) (sign : Bool) : Formula 1 8 :=
  .conj (ghEmptySeed_m (.bound 0) (.bound 1) (.bound 2))
    (.conj ((noEarlier ψ).rename Fin.castSucc)
      (.conj ((good ψ).rename (fun i => ⟨i.val+1,by omega⟩))
        ((signed ψ sign).rename Fin.succ)))

theorem extra_closed (ψ : Rt_form_m 3) (sign : Bool) : (extra ψ sign).FreeClosed :=
  ⟨ghEmptySeed_m_freeClosed _ _ _ rfl rfl rfl,
    (Definitional.Formula.freeClosed_rename ..).mpr (noEarlier_closed ψ),
    (Definitional.Formula.freeClosed_rename ..).mpr (good_closed ψ),
    (Definitional.Formula.freeClosed_rename ..).mpr (signed_closed ψ sign)⟩

def extraEnv (s z : M.Domain) (ρ : Env M 6) : Env M 8 :=
  (append ρ z).push s

variable (Z : Extensional M)
include Z in
theorem extra_read (ψ : Rt_form_m 3) (sign : Bool) (s z : M.Domain) (ρ : Env M 6) :
    Formula.satisfies (extraEnv s z ρ) (extra ψ sign) ↔
      GhEmptySeed_d s (ρ.bound 0) (ρ.bound 1) ∧
      Formula.satisfies (levelEnv s ρ) (noEarlier ψ) ∧
      Formula.satisfies ρ (good ψ) ∧
      Formula.satisfies (append ρ z) (signed ψ sign) := by
  simp only [extra,Formula.satisfies_conj_iff,Formula.satisfies_rename,ghEmptySeed_sat_l Z]
  have e1 : (extraEnv s z ρ).reindex Fin.castSucc = levelEnv s ρ := by
    exact Env.mk.injEq .. |>.mpr ⟨funext (Fin.cases rfl (fun i=>by
      change Fin.lastCases z ρ.bound i.castSucc = ρ.bound i
      exact Fin.lastCases_castSucc i)),rfl⟩
  have e2 : (extraEnv s z ρ).reindex (fun i : Fin 6 => ⟨i.val+1,by omega⟩) = ρ :=
    Env.mk.injEq .. |>.mpr ⟨funext (fun i=>by
      change Fin.lastCases z ρ.bound i.castSucc = ρ.bound i
      exact Fin.lastCases_castSucc i),rfl⟩
  have e3 : (extraEnv s z ρ).reindex Fin.succ = append ρ z := rfl
  rw [e1,e2,e3]
  rfl
#print axioms extra_read
end EmptyBasis
end UltimateL.Intro.RankMarker
