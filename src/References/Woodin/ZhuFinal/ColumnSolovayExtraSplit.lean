import ColumnSolovayNativeRead
import ColumnSolovayNoEarlier
import UltimateL_WoodinGHNativeJensenReadyBound
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
namespace EmptyBasis
variable {M : Structure.{0}}

def midEnv (η : Env M 8) : Env M 6 :=
  ⟨fun i => η.bound ⟨i.val+1,by omega⟩,η.free⟩

theorem extra_split (ext : Extensional M) (η : Env M 8) (ψ : Rt_form_m 3) (sign : Bool) :
    Formula.satisfies η (extra ψ sign) ↔
      GhEmptySeed_d (η.bound 0) (η.bound 1) (η.bound 2) ∧
      Formula.satisfies (levelEnv (η.bound 0) (midEnv η)) (noEarlier ψ) ∧
      Formula.satisfies (midEnv η) (good ψ) ∧
      Formula.satisfies (append (midEnv η) (η.bound 7)) (signed ψ sign) := by
  have eq : extraEnv (η.bound 0) (η.bound 7) (midEnv η)=η := by
    apply Env.mk.injEq .. |>.mpr
    refine ⟨funext (Fin.cases rfl (fun i => ?_)),rfl⟩
    refine Fin.lastCases rfl (fun j => ?_) i
    change Fin.lastCases (η.bound 7) (midEnv η).bound j.castSucc = η.bound j.castSucc.succ
    rw [Fin.lastCases_castSucc]
    rfl
  have q := extra_read ext ψ sign (η.bound 0) (η.bound 7) (midEnv η)
  rw [eq] at q
  exact q

variable (Z : M.Models ZF)
include Z
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

/-- A fixed native environment whose selected level is certified to have
the genuine least index of a good carrier. -/
def MinimalGood (ψ : Rt_form_m 3) (S T : M.Domain) (ρ : Env M 6) : Prop :=
  ∃ a, Ja_d S a T ∧ Local ψ S T ρ ∧
    ∀ b, M.mem b a → ∀ V, Relative.Ja_value_d S b V → ¬Local ψ S V ρ

theorem minimalGood_unique (ψ : Rt_form_m 3) {S T V : M.Domain} (ρ : Env M 6)
    (t : MinimalGood ψ S T ρ) (v : MinimalGood ψ S V ρ) : T=V := by
  obtain ⟨a,ja,la,mina⟩ := t
  obtain ⟨b,jb,lb,minb⟩ := v
  rcases KP.ordinal_trichotomy_l K ja.1 jb.1 with eq|lt|gt
  · exact ja_value_unique_l S (ZF.models_kpi_l Z) ja.2 (eq.symm ▸ jb.2)
  · exact (minb a lt T ja.2 la).elim
  · exact (mina b gt V jb.2 lb).elim

#print axioms extra_split
#print axioms minimalGood_unique
end EmptyBasis
end UltimateL.Intro.RankMarker
