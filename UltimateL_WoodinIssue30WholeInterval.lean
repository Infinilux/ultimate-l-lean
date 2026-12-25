import UltimateL_WoodinIssue30RealizedJoin
/-!
# A whole, ordinary Lévy extension captures the lower tower

One map works simultaneously on all elements of the lower extension,
and the whole new prefix is a set of the one higher tower extension.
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

variable {C} {K : N.Models KP} {x y : M.Domain}
local_alias "J₀" => kp_pair_l K

open UltimateL.Sealing
namespace TowerView
variable {Q : M.Domain} {g₀ g₁ : M.Domain → Prop}
    (u : TowerView C w δ V P g₀) (v : TowerView C w ε W Q g₁)
    (uv : M.mem δ ε) (cut : ∀ p, g₀ p ↔ g₁ p ∧ M.mem p P)


open OrdinaryTailProof
variable {α β Ka Pa Ua Kb Pb Ub : M.Domain} {h : M.Domain → Prop}

theorem whole_interval (base : Levy Z w α Ka Pa Ua) (high : Levy Z w β Kb Pb Ub)
    (gen : Generic_d M Pa Ua Pa h)
    (card : M.IsUncountableCardinal I w δ) (ao : M.IsOrdinal α)
    (bo : M.IsOrdinal β) (succ : M.SuccessorOf β δ) (ad : M.MemberSubset α δ)
    (step : u.Absorbed v (Levy.poset Z base) gen) :
    ∃ G : M.Domain → Prop, Realized v.j G ∧ Generic_d M Pb Ub Pb G ∧
      (∀ p, h p ↔ M.mem p Pa ∧ G p) ∧
      ∃ f : FullMap u.ext (extension_l M Z Pb Ub Pb G),
        ∀ a, Gval_d M Pb Ub Pb G a (f.map (u.j.map a)) := by
  let z := preserves_zf_l (Levy.poset Z base) Z gen
  let zo := ZFC.models_zf_l v.zfc
  obtain ⟨j,H,A,jg,_,_,hit,space,U,K,subK,seq,ord,gK,f,fg⟩ := step
  obtain ⟨B,S,tail,k',rk,gk,iso⟩ := realized_tail C z zo j base high u.omega bo card succ ad
    space seq ord gK (Realized.bound (i:=v.j) subK)
  have ab : M.MemberSubset α β := fun x hx => bo.transitive δ succ.predecessor_mem x (ad x hx)
  obtain ⟨G,rg,gg,same,iso'⟩ := realized_join (C:=C) base high gen j zo u.omega ao ab jg tail
    gk ⟨H,hit⟩ rk
  obtain ⟨m,mm⟩ := iso_to_full ((iso.comp_l j.map).trans_l iso'.symm_l)
  exact ⟨G,rg,gg,same,f.composed m,fun a => (mm a _).mp (fg a)⟩

end TowerView
#print axioms TowerView.whole_interval
end UltimateL.Intro.WeakCollapse.Steel66
