import UltimateL_NamedCuts

/-!
# Choosing the upper cut from cofinal windows

The requirement used here is not that Θ be regular, nor that it be
a strong limit. The internal cardinal bound and the external family
of ZFC axioms serve separate purposes.
-/
namespace UltimateL.CoveringInternal
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Prelim UltimateL.Intro

universe u
variable {D : Structure.{u}} (C : D.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

def HasInternalCuts (δ : D.Domain) : Prop :=
  ∀ μ, D.IsLimitOrdinal μ → D.mem δ μ →
    ∃ θ, D.mem μ θ ∧ WindowCard I δ θ ∧
      ∃ T, V_d I θ T ∧ ∀ n, (rt_model_l T n).Models ZFC

variable {δ θ μ : D.Domain}

theorem HasInternalCuts.admits (high : HasInternalCuts C δ) : AdmitsCuts C δ := by
  intro k ω V P R p κ f μ B sc tower cond lim dm base ki fi
  obtain ⟨μ₁,s₁,u₁⟩ := ZF.cardinalSuccessor_existsUnique Z I lim.1
  obtain ⟨μ₂,s₂,u₂⟩ := ZF.cardinalSuccessor_existsUnique Z I s₁.1.1
  obtain ⟨η,sum,uη⟩ := ZF.ordinalAddition_existsUnique Z I μ₂
    (tower.omega.isOrdinal (ZF.modelsKP Z))
  obtain ⟨above,hη⟩ := add_omega_limit I Z tower.omega s₂.1.1 sum
  have into := hη.1.transitive _ above _ (s₂.1.1.transitive _ s₂.2.1 _
    (s₁.1.1.transitive _ s₁.2.1 _ dm))
  obtain ⟨θ,ht,window,E,rank,model⟩ := high η hη into
  refine ⟨θ,realize_at_window_zfc C sc tower cond dm base ki fi window ?_ rank model⟩
  intro a b c sa sb sum'
  have ea := u₁ a sa
  subst a
  have eb := u₂ b sb
  subst b
  exact (uη c sum').symm ▸ ht

end UltimateL.CoveringInternal
