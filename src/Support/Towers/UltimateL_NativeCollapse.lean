import UltimateL_NativeCountable
import UltimateL_PrelimImage
import UltimateL_GenericWindow

/-!
# The well-founded, extensional restricted ultrapower in Lemma 2.17

Here the restriction below j_G(X) is identified with the image of precisely
the representatives taking values in X.  Any Mostowski collapse agrees
pointwise with the seed factor.  This concerns the ultrapower assertion;
the separate comparison of rank segments of forcing extensions requires
additional arguments.
-/
namespace UltimateL.Seed
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Stationary
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.CollapseTrace UltimateL.Factor
universe u v w
variable {M : Structure.{u}} {N : Structure.{v}} {U : Structure.{w}}
  {j : M.Domain → N.Domain} {k : U.Domain → N.Domain}

set_predicate Transitive_d / transitive_m (X) in M := ⟪∀ y ∈ X, ∀ z ∈ y, z ∈ X⟫

theorem transitive_map (e : Pe_d (M := M) (N := N) j)
    {X : M.Domain} (h : M.TransitiveSet X) : N.TransitiveSet (j X) := by
  let ρ : Env M 1 := ⟨fun _ => X, fun _ => X⟩
  exact (transitive_sat_l (image_env_l j ρ) .newest).mp
    ((e _ (by simp -implicitDefEqProofs) ρ).mp ((transitive_sat_l ρ .newest).mpr h))

/-- The ordinary Mostowski recursion on the predecessor domain of p. -/
def IsCollapse (U : Structure.{w}) (N : Structure.{v}) (p : U.Domain)
    (π : Elem U p → N.Domain) : Prop :=
  ∀ a y, N.mem y (π a) ↔ ∃ b, predMem b a ∧ π b = y

/-- Extensionality, external well-foundedness, and the unique transitive
collapse, including equality of its range with X. -/
structure Collapsed (U : Structure.{w}) (N : Structure.{v}) (p : U.Domain)
    (X : N.Domain) (k : U.Domain → N.Domain) : Prop where
  iso : IsoBelow U N p X k
  wellFounded : WellFounded (predMem (V := U) (A := p))
  extensional : ∀ a b : Elem U p, (∀ c, predMem c a ↔ predMem c b) → a = b
  collapse : IsCollapse U N p (fun a => k a.val)
  unique : ∀ π, IsCollapse U N p π → ∀ a, π a = k a.val
  range : ∀ π, IsCollapse U N p π → ∀ y, N.mem y X ↔ ∃ a, π a = y

theorem IsoBelow.collapse {p : U.Domain} {X : N.Domain} (iso : IsoBelow U N p X k)
    (tr : N.TransitiveSet X) (en : Extensional N) (wf : WellFounded N.mem) :
    Collapsed U N p X k := by
  let f (a : Elem U p) := k a.val
  have wf' : WellFounded (predMem (V := U) (A := p)) :=
    Subrelation.wf (fun {a b} h => (iso.mem _ _).mp h) (InvImage.wf f wf)
  have inX (a : Elem U p) : N.mem (f a) X := iso.image ▸ (iso.mem _ _).mp a.property
  have wrap (y) (h : N.mem y X) : ∃ a, f a = y := by
    obtain ⟨a, ha, hit⟩ := iso.onto y h
    exact ⟨⟨a, ha⟩, hit⟩
  have collapse : IsCollapse U N p f := by
    intro a y
    constructor
    · intro hy
      obtain ⟨b, rfl⟩ := wrap y (tr _ (inX a) y hy)
      exact ⟨b, (iso.mem _ _).mpr hy, rfl⟩
    · rintro ⟨b, hb, rfl⟩
      exact (iso.mem _ _).mp hb
  have unique (π) (hπ : IsCollapse U N p π) (a) : π a = f a := by
    refine wf'.induction (C := fun a => π a = f a) a ?_
    intro b ih
    apply en.eq_of_same_members
    intro y
    rw [hπ b y, collapse b y]
    exact ⟨fun ⟨c, hc, eq⟩ => ⟨c, hc, (ih _ hc).symm.trans eq⟩,
      fun ⟨c, hc, eq⟩ => ⟨c, hc, (ih _ hc).trans eq⟩⟩
  refine ⟨iso, wf', ?_, collapse, unique, ?_⟩
  · intro a b same
    apply Subtype.ext
    apply iso.inj
    apply en.eq_of_same_members
    intro y
    change N.mem y (f a) ↔ N.mem y (f b)
    rw [collapse a y, collapse b y]
    exact exists_congr fun c => and_congr (same c) Iff.rfl
  · intro π hp y
    constructor
    · intro hy
      obtain ⟨a, rfl⟩ := wrap y hy
      exact ⟨a, unique π hp a⟩
    · rintro ⟨a, rfl⟩
      rw [unique π hp a]
      exact inX a

section Endpoints
variable (e : Pe_d (M := M) (N := N) j) (n : N.Models KP)
    (C : M.Models ZFC) {ω δ V P R B θ : M.Domain} (hω : M.IsOmega ω) (lim : M.IsLimitOrdinal δ)
    (rank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) δ V)
    (order : OrderGraph M P R)
local notation "Z" => ZFC.models_zf_l C
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))

/-- The two alternatives from Claims 2.14 and 2.17.2; in the countable
case the codes are supplied by `code_from_cover`. -/
def Branch (X : M.Domain) : Prop :=
  (Ft_carrier_d I ω V P ∧ Nonempty (SameHeight M N δ (j δ)) ∧ M.IsCardinal I δ ∧
    ∀ x, N.mem x (j X) → ∃ Y, N.mem x (j Y) ∧ Small n (j δ) (j Y)) ∨
  (Ct_carrier_d I ω V P ∧ ∀ x, N.mem x (j X) → Coded M N j δ x)

include hω lim rank in
/-- Ultrapower conclusion of 2.17 in a specified ambient model. No generic
filter for the local tower is an input here: it is obtained from the
self-genericity of the rank trace. -/
theorem ultrapower (wf : WellFounded N.mem)
    (window : V_d I θ B) (above : M.mem V B)
    (sg : Capture.selfGeneric (CaptureModel.towerSupport N) (CaptureModel.towerMember N)
      (CaptureModel.members N) (GenericCriterion.Maximal N (j P) (j R) (j P))
      (Capture.trace (ran (M := M) (N := N) j) (CaptureModel.members N (j B))))
    (X : M.Domain) (tr : M.TransitiveSet X)
    (branch : Branch (ω := ω) (δ := δ) (V := V) (P := P) (j := j) n C X) :
    ∃ (g : Generic_d M P R P (Induced M N j P)) (p : (ft_structure_l Z order g).Domain),
      Ft_image_d Z order g X p ∧
      (∀ q, ft_member_d Z order g q p ↔
        ∃ r : Ft_rep_m I (Induced M N j P), ft_class_l Z order g r = q ∧
          M.IsSetFunctionFromTo I r.graph r.condition X) ∧
      Collapsed (ft_structure_l Z order g) N p (j X) (factor e n Z order g) := by
  have carrier : Ft_carrier_d I ω V P ∨ Ct_carrier_d I ω V P :=
    branch.imp And.left And.left
  have g := generic_in_rank_window e C n hω (wf.apply _) lim rank window above carrier order sg
  obtain ⟨p, hp⟩ := ft_image_total_l Z order g X
  refine ⟨g, p, hp, fun _ => Prelim.mem_image_iff Z order g hp, ?_⟩
  apply IsoBelow.collapse _ (transitive_map e tr) n.1 wf
  rcases branch with ⟨full, ⟨s⟩, card, cover⟩ | ⟨count, code⟩
  · exact full_iso e n C hω lim rank full order g wf s card hp cover
  · exact countable_iso e n C hω lim rank count order g hp code

end Endpoints
end UltimateL.Seed
