import UltimateL_WoodinIssue30TowerAtoms
/-!
# Steel 6.6: the small tower quotient is exactly the second collapse

Equality in this quotient is Ft_atom_d Eq. Membership is lifted from
Ft_atom_d mem, not defined by pulling an arbitrary relation back.
Constants induce the very same j used in the pointwise comparison.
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


variable {O : Structure.{v}} {σ : O.Domain → M.Domain} {j : N.Domain → O.Domain}

structure Presentation (C : M.Models ZFC) (w V X : M.Domain) (π : N.Domain → M.Domain)
    (K : N.Models KP) (σ : O.Domain → M.Domain) (j : N.Domain → O.Domain) where
  value : Rep C w V X π K → O.Domain
  read : ∀ r, Value r (σ (value r))
  onto : ∀ z, ∃ r, value r = z
  same : ∀ r s, Ft_atom_d J₀ Eq r s ↔ value r = value s
  member : ∀ r s, Ft_atom_d J₀ N.mem r s ↔ O.mem (value r) (value s)
  constants : ∀ z, ∃ r : Rep C w V X π K, Ft_const_d J₀ z r
  constant : ∀ z r, Ft_const_d J₀ z r → value r = j z

theorem Prepared.presentation (p : Prepared C w Λ V θ H b χ L B X)
    (cond : Ct_cond_d I w V b) (im : Image C w Λ H X Y) (ey : Bh_elem_d I w H Y)
    (sub : M.MemberSubset X Y) (K : N.Models KP) (q : OnAtoms Φ)
    (left : MapOn X Φ π) (right : MapOn Y Φ σ) (tri : ∀ z, σ (j z) = π z) :
    Nonempty (Presentation C w V X π K σ j) := by
  have existsVal (r : Rep C w V X π K) : ∃ z, Value r (σ z) := by
    obtain ⟨x,ev⟩ := (q.lift left r).value
    have xy := p.arbitrary left q.filters im ey sub (q.lift left r) ev
    obtain ⟨z,rfl⟩ := (right.range x).mp xy
    exact ⟨z,ev⟩
  obtain ⟨val,read⟩ := Classical.axiomOfChoice existsVal
  refine ⟨val,read,?_,?_,?_,p.constants left q K cond,?_⟩
  · intro z
    obtain ⟨r,e⟩ := (p.range_iff left q K im ey sub _).mp (right.in_range z)
    exact ⟨r,right.inj ((q.lift left r).unique (read r) e)⟩
  · intro r s
    exact (p.atoms left q r s (read r) (read s)).1.trans ⟨fun h => right.inj h,congrArg σ⟩
  · intro r s
    exact (p.atoms left q r s (read r) (read s)).2.trans (right.mem _ _).symm
  · intro z r h
    apply right.inj
    rw [tri]
    exact (q.lift left r).unique (read r) (Prepared.constant_value left q r z h)

namespace Presentation
variable (h : Presentation C w V X π K σ j)

def classes : Setoid (Rep C w V X π K) where
  r := Ft_atom_d J₀ Eq
  iseqv :=
    ⟨fun r => (h.same r r).mpr rfl,
      fun {r s} e => (h.same s r).mpr ((h.same r s).mp e).symm,
      fun {r s t} e f => (h.same r t).mpr (((h.same r s).mp e).trans ((h.same s t).mp f))⟩

def collapse : Quotient h.classes → O.Domain :=
  Quotient.lift h.value (fun r s e => (h.same r s).mp e)

def mem (x y : Quotient h.classes) : Prop :=
  Quotient.liftOn₂ x y (Ft_atom_d J₀ N.mem) (by
    intro r s r' s' a b
    exact propext ((h.member r s).trans
      ((show O.mem (h.value r) (h.value s) ↔ O.mem (h.value r') (h.value s') by
        rw [(h.same _ _).mp a,(h.same _ _).mp b]).trans (h.member r' s').symm)))

theorem iso :
    Function.Injective h.collapse ∧ (∀ z, ∃ x, h.collapse x = z) ∧
    (∀ x y, h.mem x y ↔ O.mem (h.collapse x) (h.collapse y)) ∧
    (∀ z, ∃ r, Ft_const_d J₀ z r ∧ h.collapse (Quotient.mk h.classes r) = j z) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro x y
    exact Quotient.inductionOn₂ x y fun r s e => Quotient.sound ((h.same r s).mpr e)
  · intro z
    obtain ⟨r,e⟩ := h.onto z
    exact ⟨Quotient.mk h.classes r,e⟩
  · intro x y
    exact Quotient.inductionOn₂ x y h.member
  · intro z
    obtain ⟨r,f⟩ := h.constants z
    exact ⟨r,f,h.constant z r f⟩
end Presentation

#print axioms Prepared.presentation
#print axioms Presentation.iso
end UltimateL.Intro.WeakCollapse.Steel66
