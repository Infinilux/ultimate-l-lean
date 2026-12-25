import UltimateL_WoodinIssue30TowerRestricted
/-!
# Steel 6.6: finite reflection supplies each real tower and its test sets

The first collapse only needs KP plus this one finite query. We obtain
all internal tower orders and the sets D + incompatible used to pass
from predensity to genericity for arbitrary D dense below a condition.
-/
namespace UltimateL.Intro.WeakCollapse.Steel66
open YesMetaZFC.SetTheory
open Steel67
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open FiniteShell
universe u v
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {w χ H Λ θ A U X Y T G δ ε V W P R : M.Domain}

variable {N : Structure.{v}} {Φ : List Lr_formula} {π : N.Domain → M.Domain}

variable {B D L J b t γ η a d f g : M.Domain}


section
variable (K : M.Models KP)
local_alias "J₀" => kp_pair_l K

set_predicate TowerChain / towerChain_m (a:2) bound in M using J₀,K.1 :=
  ⟪∀ δ ∈ a[1] ,
    (woodin_sat_l(δ) ∧ ∃ γ ∈ δ, ∀ ε ∈ δ, woodin_sat_l(ε) → ε ∈ γ) →
    ∃ W Q R, V_d(δ,W) ∧ (∀ c, c ∈ Q ↔ Ct_cond_d(a[0] ,W,c)) ∧
      (∀ c d, Rd_entry_d(c,d,R) ↔ c ∈ Q ∧ d ∈ Q ∧ Ft_le_d(c,d)) ∧
      (∀ c ∈ Q, Rd_entry_d(c,c,R)) ∧
      (∀ e ∈ Q, ∀ d ∈ Q, ∀ c ∈ Q, Rd_entry_d(e,d,R) → Rd_entry_d(d,c,R) →
        Rd_entry_d(e,c,R)) ∧
      ∀ D p, ∃ E, ∀ c, c ∈ E ↔ c ∈ Q ∧ (c ∈ D ∨
        ¬ (∃ d ∈ Q, Rd_entry_d(d,p,R) ∧ Rd_entry_d(d,c,R)))⟫
end

def Completed (Q R : M.Domain) : Prop :=
  ∀ D p, ∃ E, ∀ c, M.mem c E ↔ M.mem c Q ∧ (M.mem c D ∨
    ¬ (∃ d, M.mem d Q ∧ Entry_d M d p R ∧ Entry_d M d c R))

structure TrueOrder (K : M.Models KP) (w W Q R : M.Domain) : Prop where
  carrier : Ct_carrier_d (kp_pair_l K) w W Q
  order : ∀ a d, Entry_d M a d R ↔ M.mem a Q ∧ M.mem d Q ∧ Ft_le_d a d
  po : Cond_order_d M Q R Q
  completed : Completed (M:=M) Q R

noncomputable def chainQ : Lr_formula := ⟨2,towerChain_m,towerChain_m_freeClosed⟩

include C in
theorem chain (hw : M.IsOmega w) (ρ : Env M 2)
    (hn : ρ.bound 0 = w) : Formula.satisfies ρ towerChain_m := by
  rw [towerChain_sat_l k]
  intro δ _ wd
  obtain ⟨_,W,_,_,reg,_,rank,_⟩ := wd.1
  obtain ⟨Q,R,car,ord,po,_⟩ := ct_rank_exists_l C hw reg.isLimitOrdinal rank
  refine ⟨W,Q,R,rank,?_,ord,po.refl,?_,?_⟩
  · subst w
    exact car
  · exact fun e he d hd c hc => po.trans e d c he hd hc
  · intro D p
    obtainₛ E, spec := ⟪c ∈ Q | c ∈ D ∨
      ¬ (∃ d ∈ Q, Rd_entry_d(d,p,R) ∧ Rd_entry_d(d,c,R))⟫ using I
    exact ⟨E,spec⟩

variable {C}
include C in
theorem MapOn.towers (f : MapOn X Φ π) (test : chainQ ∈ Φ)
    (K : N.Models KP) {n : N.Domain} (hw : M.IsOmega (π n)) (l d : N.Domain)
    (dl : N.mem d l) (wd : StageWoodin K d) :
    ∃ W Q R, V_d (kp_pair_l K) d W ∧ TrueOrder K n W Q R := by
  let ρ : Env N 2 := ⟨fun i => [n,l].get i,fun _ => n⟩
  have h := f.sat chainQ test ρ
  change Formula.satisfies ρ towerChain_m ↔ Formula.satisfies (image_env_l π ρ) towerChain_m at h
  have e := h.mpr (chain C hw (image_env_l π ρ) rfl)
  rw [towerChain_sat_l K] at e
  obtain ⟨W,Q,R,rank,car,ord,refl,trans,done⟩ := e d dl wd
  refine ⟨W,Q,R,rank,car,ord,⟨refl,?_,?_⟩,done⟩
  · intro a b c ha hb hc
    exact trans a ha b hb c hc
  · intro a _ h
    exact False.elim (KP.mem_irrefl_d K Q ((ord a Q).mp h).2.1)

#print axioms chain
#print axioms MapOn.towers
end UltimateL.Intro.WeakCollapse.Steel66
