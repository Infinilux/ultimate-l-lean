import UltimateL_WoodinIssue30ActualAbsorption
import UltimateL_WoodinSmallTail
/-!
# Actual filters in one common extension

A dense pushforward and a product of filters, computed by the original
ground graphs, are sets of that same extension. No new forcing is used.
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
open OrdinaryTailProof
variable {O : Structure.{v}} {i : FullMap M O} {J₀' : O.Models ZF}
  {Q S F : M.Domain} {g₀ g₁ : M.Domain → Prop}


def Realized (i : FullMap M O) (g : M.Domain → Prop) :=
  ∃ H, ∀ y, O.mem y H ↔ ∃ p, g p ∧ i.map p = y

namespace Realized

theorem bound {H : O.Domain} (sub : O.MemberSubset H (i.map P)) :
    Realized i (fun p => O.mem (i.map p) H) := by
  refine ⟨H,?_⟩
  intro y
  constructor
  · intro h
    obtain ⟨p,_,rfl⟩ := (i.full P y).mp (sub _ h)
    exact ⟨p,h,rfl⟩
  · rintro ⟨p,h,rfl⟩
    exact h

variable (C : M.Models ZFC) (zo : O.Models ZF)
include C zo

theorem push (d : Dmap_d P R P Q S Q F) (r : Realized i g₀) :
    Realized i (Push_generic_d Q S F g₀) := by
  obtain ⟨H,hit⟩ := r
  let A := i.map Q
  let T := i.map S
  let L := i.map F
  obtainₛ Y,read := ⟪q ∈ A | ∃ p ∈ H, ∃ x ∈ A, rd_entry0_sat_l(p,x,L) ∧ rd_entry0_sat_l(x,q,T)⟫
  refine ⟨Y,?_⟩
  intro y
  apply (read y).trans
  constructor
  · rintro ⟨hy,p,hp,x,hx,px,xy⟩
    obtain ⟨q,hq,rfl⟩ := (i.full Q y).mp hy
    obtain ⟨a,ha,rfl⟩ := (hit p).mp hp
    obtain ⟨b,_,rfl⟩ := (i.full Q x).mp hx
    exact ⟨q,⟨hq,a,b,ha,(link_entry k zo.1 i a b F).mpr px,
      (link_entry k zo.1 i b q S).mpr xy⟩,rfl⟩
  · rintro ⟨q,⟨hq,a,b,ha,ab,bq⟩,rfl⟩
    exact ⟨i.mem.mpr hq,i.map a,(hit _).mpr ⟨a,ha,rfl⟩,i.map b,i.mem.mpr (d.domain a b ab).2.1,
      (link_entry k zo.1 i a b F).mp ab,(link_entry k zo.1 i b q S).mp bq⟩

theorem product (r : Realized i g₀) (s : Realized i g₁) (J : M.Domain) :
    Realized i (fun p => M.mem p J ∧ ∃ a b, KPair_d M p a b ∧ g₀ a ∧ g₁ b) := by
  obtain ⟨H,h⟩ := r
  obtain ⟨K,s⟩ := s
  let A := i.map J
  obtainₛ Y,read := ⟪p ∈ A | ∃ a ∈ H, ∃ b ∈ K, kpair0_sat_l(p,a,b)⟫
  refine ⟨Y,?_⟩
  intro y
  apply (read y).trans
  constructor
  · rintro ⟨hy,x,hx,z,hz,pair⟩
    obtain ⟨p,hp,rfl⟩ := (i.full J y).mp hy
    obtain ⟨a,ha,rfl⟩ := (h x).mp hx
    obtain ⟨b,hb,rfl⟩ := (s z).mp hz
    obtain ⟨a',b',ab,ea,eb⟩ := image_kpair_pull_l k zo.1 i.map i.inj i.full pair
    obtain rfl := i.inj ea
    obtain rfl := i.inj eb
    exact ⟨p,⟨hp,_,_,ab,ha,hb⟩,rfl⟩
  · rintro ⟨p,⟨hp,a,b,pair,ha,hb⟩,rfl⟩
    exact ⟨i.mem.mpr hp,i.map a,(h _).mpr ⟨a,ha,rfl⟩,i.map b,(s _).mpr ⟨b,hb,rfl⟩,
      image_kpair_l i.map i.full pair⟩

end Realized
#print axioms Realized.push
#print axioms Realized.product
end UltimateL.Intro.WeakCollapse.Steel66
