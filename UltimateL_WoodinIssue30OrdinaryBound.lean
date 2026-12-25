import UltimateL_WoodinIssue30PrefixSound
import YesMetaZFC.SetTheory.Card.FiniteOrdinal
import YesMetaZFC.SetTheory.Card.FiniteImage
/-!
# Every ordinary condition is bounded, including singular and nonstandard heights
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
set_predicate RowAt / rowAt_m (t a) in M :=
  ⟪∃ x y n, kpair0_sat_l(t,x,y) ∧ kpair0_sat_l(x,a,n)⟫

theorem row_unique {t a b : M.Domain}
    (r : RowAt t a) (s : RowAt t b) : a = b := by
  obtain ⟨x,y,n,xy,an⟩ := r
  obtain ⟨z,w,m,zw,bm⟩ := s
  obtain ⟨rfl,_⟩ := kpair_injective_l M xy zw
  exact (kpair_injective_l M an bm).1

theorem ordinary_bound (C : M.Models ZFC) (hw : M.IsOmega w) (lim : M.IsLimitOrdinal Λ)
    {p : M.Domain} (lev : Levy Z w Λ X P R) (hp : M.mem p P) :
    ∃ β, M.mem β Λ ∧ ∀ A B S, Levy Z w β A B S → M.mem p B := by
  obtain ⟨⟨⟨fn,typed⟩,fin⟩,law⟩ := (lev.conditions p).mp hp
  obtainₛ D,row := ⟪a ∈ Λ | ∃ t ∈ p, RowAt(t,a)⟫
  obtainₛ (point) F,ff,read := ⟪t ∈ p ↦ a ∈ D | RowAt(t,a)⟫ using I
  case value =>
    intro t ht
    obtain ⟨x,y,pair⟩ := fn.1 t ht
    obtain ⟨a,ha,n,_,an,_⟩ := law x y ⟨t,pair,ht⟩
    have r : RowAt t a := ⟨x,y,n,pair,an⟩
    exact ⟨a,(row a).mpr ⟨ha,t,ht,r⟩,r,fun b h => row_unique r h⟩
  have onto : M.IsSetSurjectiveOnto I F p D := by
    intro a ha
    obtain ⟨_,t,ht,r⟩ := (row a).mp ha
    exact ⟨t,ht,(read t a).mpr ⟨ht,r⟩⟩
  have fd := ZF.finite_image_l I Z hw fin ff onto
  have un : M.IsUnionOf Λ Λ := fun a =>
    ⟨lim.2.2 a,fun ⟨b,hb,ab⟩ => lim.1.transitive _ hb _ ab⟩
  obtain ⟨β,bl,sub⟩ := ZF.finite_union_bound_l I Z hw lim.1 un lim.2.1 fd
    (fun a ha => ((row a).mp ha).1)
  refine ⟨β,bl,?_⟩
  intro A B S low
  have values : LevyValues w β p := by
    intro x y xy
    obtain ⟨a,ha,n,hn,pair,ya⟩ := law x y xy
    obtain ⟨t,tt,ht⟩ := xy
    exact ⟨a,sub a ((row a).mpr ⟨ha,t,ht,x,y,n,tt,pair⟩),n,hn,pair,ya⟩
  refine (low.conditions p).mpr ⟨⟨⟨fn,?_⟩,fin⟩,values⟩
  intro x y xy
  obtain ⟨a,ha,n,hn,pair,ya⟩ := values x y xy
  exact ⟨(low.positions x).mpr ⟨a,ha,n,hn,pair⟩,(lim.1.mem bl).transitive a ha y ya⟩

#print axioms ordinary_bound
end UltimateL.Intro.WeakCollapse.Steel66
