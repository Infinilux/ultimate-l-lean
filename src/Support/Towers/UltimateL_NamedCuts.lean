import UltimateL_NamedParameter
import UltimateL_TowerReduction

/-!
# Local rank choices for the two-tower argument

The tower construction only asks for a single realisation at each
prescribed lower cut. The condition below deliberately separates this
request from the large cardinal hypotheses used to meet it.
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

/-- For each finite record of input data, choose the upper rank only
after the lower rank, the representative and the condition are fixed. -/
def AdmitsCuts (δ : D.Domain) : Prop :=
  ∀ {k : Kind} {ω V P R p κ f μ B : D.Domain},
    SupercompactAt I δ → Tower I k ω δ V P R → D.mem p P →
    D.IsLimitOrdinal μ → D.mem δ μ → V_d I μ B → D.mem κ B → D.mem f B →
    ∃ θ a, Parameters.ForInput a k ω κ δ μ θ V P R p f ∧
      (∀ ne, (rt_model_l a.thetaRank ne).Models ZFC) ∧
      ∃ L Q S T J O, a.Realized I L Q S T J O

theorem UnboundedInaccessibles.admits {δ : D.Domain} (high : UnboundedInaccessibles C) :
    AdmitsCuts C δ := by
  intro k ω V P R p κ f μ B sc tower cond lim dm base ki fi
  obtain ⟨θ,lt,reg,strong⟩ := high μ lim.1
  obtain ⟨a,spec,_,model,real⟩ :=
    realize_at_inaccessible C sc tower cond dm base ki fi lt reg strong
  exact ⟨θ,a,spec,model,real⟩

variable {k : Kind} {ω δ V P R p κ f μ B : D.Domain} {n : Nat}

theorem parameter_of_cuts (enum : Nat → D.Domain) (onto : Function.Surjective enum)
    (select : AdmitsCuts C δ) (sc : SupercompactAt I δ) (tower : Tower I k ω δ V P R)
    (cond : D.mem p P) (lim : D.IsLimitOrdinal μ) (dm : D.mem δ μ)
    (base : V_d I μ B) (ki : D.mem κ B) (fi : D.mem f B)
    (v : Fin n → D.Domain) (tv : ∀ i, D.mem (v i) B) :
    ∃ θ a, Parameters.ForInput a k ω κ δ μ θ V P R p f ∧
      ∃ L Q S T J O, a.Realized I L Q S T J O ∧
        ∃ K, ∃ s : NamedStart C a J O K, ∃ t : Fin n → (rt_model_l s.z.B s.z.nb).Domain,
          ∀ i, (s.z.j (t i)).val = v i := by
  obtain ⟨θ,a,spec,model,L,Q,S,T,J,O,real⟩ := select sc tower cond lim dm base ki fi
  refine ⟨θ,a,spec,L,Q,S,T,J,O,real,?_⟩
  have sc' : SupercompactAt I a.delta := spec.delta.symm ▸ sc
  exact start_with_parameter_internal C enum onto real.toData sc' model real.upper
    v (fun i => param_low C real.toRankData (spec.lam.symm ▸ base) (tv i))

end UltimateL.CoveringInternal
