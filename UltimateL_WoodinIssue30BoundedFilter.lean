import UltimateL_WoodinIssue30TowerChain
/-!
# Steel 6.6: from real predense tests to YesMetaZFC Generic_d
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


variable {C} {K : M.Models KP} {Q : M.Domain} {G₀ : M.Domain → Prop}

structure TowerFilter (K : M.Models KP) (w V : M.Domain) (G₀ : M.Domain → Prop) : Prop where
  proper : ∀ a, G₀ a → Ct_cond_d (kp_pair_l K) w V a
  inhabited : ∃ a, G₀ a
  up : ∀ a d, G₀ a → Ct_cond_d (kp_pair_l K) w V d → Ft_le_d a d → G₀ d
  directed : ∀ a d, G₀ a → G₀ d → ∃ e, G₀ e ∧ Ft_le_d e a ∧ Ft_le_d e d

namespace TrueOrder
variable (o : TrueOrder K w W Q R)
include o

theorem self_dense : Ct_predense_d (kp_pair_l K) w W Q := by
  intro a ha
  have aq := (o.carrier a).mpr ha
  have e := ((o.order a a).mp (o.po.refl a aq)).2.2
  exact ⟨a,aq,ha,a,ha,e,e⟩

theorem generic (flt : TowerFilter K w W G₀)
    (hits : ∀ E, M.MemberSubset E Q → Ct_predense_d (kp_pair_l K) w W E →
      ∃ c, G₀ c ∧ M.mem c E) :
    Generic_d M Q R Q G₀ := by
  have belongs a ha := (o.carrier a).mpr (flt.proper a ha)
  have nz a (aq : M.mem a Q) : a ≠ Q := fun h => KP.mem_irrefl_d K Q (h ▸ aq)
  refine ⟨fun a h => ⟨belongs a h,nz a (belongs a h)⟩,flt.inhabited,?_,?_,?_⟩
  · intro a d h dq e
    exact flt.up a d h ((o.carrier d).mp dq) ((o.order a d).mp e).2.2
  · intro a d h k
    obtain ⟨e,g,ea,ed⟩ := flt.directed a d h k
    exact ⟨e,g,(o.order e a).mpr ⟨belongs e g,belongs a h,ea⟩,
      (o.order e d).mpr ⟨belongs e g,belongs d k,ed⟩⟩
  · intro p hp D dense
    obtain ⟨E,spec⟩ := o.completed D p
    have pred : Ct_predense_d (kp_pair_l K) w W E := by
      intro a ha
      have aq := (o.carrier a).mpr ha
      by_cases h : ∃ d, M.mem d Q ∧ Entry_d M d p R ∧ Entry_d M d a R
      · obtain ⟨d,dq,dp,da⟩ := h
        obtain ⟨e,⟨eq,_,ed⟩,eD⟩ := dense d ⟨dq,nz d dq,dp⟩
        have he := (o.carrier e).mp eq
        have ea := o.po.trans e d a eq dq aq ed da
        exact ⟨e,(spec e).mpr ⟨eq,.inl eD⟩,he,e,he,
          ((o.order e a).mp ea).2.2,((o.order e e).mp (o.po.refl e eq)).2.2⟩
      · have le := ((o.order a a).mp (o.po.refl a aq)).2.2
        exact ⟨a,(spec a).mpr ⟨aq,.inr h⟩,ha,a,ha,le,le⟩
    obtain ⟨a,h,ae⟩ := hits E (fun c hc => ((spec c).mp hc).1) pred
    cases ((spec a).mp ae).2 with
    | inl ad => exact ⟨a,h,ad⟩
    | inr bad =>
        obtain ⟨e,g,ep,ea⟩ := flt.directed p a hp h
        exact False.elim (bad ⟨e,belongs e g,
          (o.order e p).mpr ⟨belongs e g,belongs p hp,ep⟩,
          (o.order e a).mpr ⟨belongs e g,belongs a h,ea⟩⟩)

end TrueOrder
#print axioms TrueOrder.generic
end UltimateL.Intro.WeakCollapse.Steel66
