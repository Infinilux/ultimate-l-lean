import UltimateL_WoodinIssue30OrdinaryStep
/-!
# Ordinary finite partial function collapse, read in the KP hull

The same formula is used both for internal tower cuts and for the
entire collapse in W. No collection scheme over external parameters.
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

section
variable (J : M.Models KP)
local_alias "I₁" => kp_pair_l J

set_predicate Standard / standard_m (w α X P S) in M using I₁,J.1 :=
  ⟪Formula.satisfies_isCartesianProduct_iff(X,α,w) ∧
    (∀ p, p ∈ P ↔ Fn_d(w,X,α,p) ∧
      (∀ a b, rd_entry0_sat_l(a,b,p) → ∃ ξ ∈ α, ∃ n ∈ w, kpair0_sat_l(a,ξ,n) ∧ b ∈ ξ)) ∧
    (∀ p q, rd_entry0_sat_l(p,q,S) ↔ p ∈ P ∧ q ∈ P ∧ q ⊆ p)⟫

set_predicate StandardExists / standardExists_m (a:2) bound in M using J :=
  ⟪∃ X P S, Standard(a[0] ,a[1] ,X,P,S)⟫

end
noncomputable def standardQ : Lr_formula := ⟨2,standardExists_m,standardExists_m_freeClosed⟩

theorem as_standard (z : M.Models ZF) {w α X P S : M.Domain} :
    Standard (ZF.modelsKP z) w α X P S ↔ Levy z w α X P S :=
  ⟨fun h => ⟨h.1,h.2.1,h.2.2⟩,fun h => ⟨h.positions,h.conditions,h.order⟩⟩

include C in
theorem MapOn.has_standard (f : MapOn X Φ π) (test : standardQ ∈ Φ)
    (K : N.Models KP) (n a : N.Domain) : ∃ X P S, Standard K n a X P S := by
  let ρ : Env N 2 := ⟨Fin.cases n (fun _ => a),fun _ => a⟩
  have e := f.sat standardQ test ρ
  change Formula.satisfies ρ standardExists_m ↔ Formula.satisfies (image_env_l π ρ) standardExists_m at e
  rw [standardExists_sat_l K,standardExists_sat_l k] at e
  obtain ⟨D,P,S,h⟩ := levy_exists Z (π n) (π a)
  exact e.mpr ⟨D,P,S,(as_standard Z).mpr h⟩

section
variable {J : M.Models KP} {w α X P S X' P' S' : M.Domain}

theorem Standard.unique (h : Standard J w α X P S) (h' : Standard J w α X' P' S') :
    X = X' ∧ P = P' := by
  obtain rfl := product_unique J h.1 h'.1
  exact ⟨rfl,J.1.eq_of_same_members _ _ (fun p => (h.2.1 p).trans (h'.2.1 p).symm)⟩

theorem Standard.poset (h : Standard J w α X P S) : Cond_order_d M P S P where
  refl a ha := (h.2.2 a a).mpr ⟨ha,ha,fun _ hx => hx⟩
  trans a b c ha _ hc ab bc := (h.2.2 a c).mpr
    ⟨ha,hc,fun x hx => ((h.2.2 a b).mp ab).2.2 x (((h.2.2 b c).mp bc).2.2 x hx)⟩
  zero p _ r := (KP.mem_irrefl_d J P ((h.2.2 p P).mp r).2.1).elim

theorem Standard.subset {β} (h : Standard J w α X P S)
    (h' : Standard J w β X' P' S') (sub : M.MemberSubset α β) :
    M.MemberSubset P P' := by
  intro p hp
  obtain ⟨⟨⟨fn,typed⟩,fin⟩,law⟩ := (h.2.1 p).mp hp
  apply (h'.2.1 p).mpr
  refine ⟨⟨⟨fn,?_⟩,fin⟩,?_⟩
  · intro x y xy
    obtain ⟨hx,hy⟩ := typed x y xy
    obtain ⟨a,ha,n,hn,pair⟩ := (h.1 x).mp hx
    exact ⟨(h'.1 x).mpr ⟨a,sub _ ha,n,hn,pair⟩,sub _ hy⟩
  · intro x y xy
    obtain ⟨a,ha,n,hn,pair,m⟩ := law x y xy
    exact ⟨a,sub _ ha,n,hn,pair,m⟩

end
#print axioms MapOn.has_standard
end UltimateL.Intro.WeakCollapse.Steel66
