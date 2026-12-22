import UltimateL_CaptureModel
import UltimateL_LocalGeneric
import UltimateL_GenericCriterion
import YesMetaZFC.Model.SetTheory.ProjectEmbedding
import YesMetaZFC.SetTheory.Stationary.CountableMeet

/-!
# Poveda 2.14–2.16: inverse collapse and the seed

`M` is the collapsed structure, `N` the ambient structure, and `j` the
inverse collapse. We work with the upstream first-order elementarity
predicate `Pe_d`.  Images of sets are distinct from sets of images.
-/

namespace UltimateL.CollapseTrace

open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.GenericCriterion
open UltimateL.CaptureModel

universe u v
variable {M : Structure.{u}} {N : Structure.{v}} {j : M.Domain → N.Domain}

def image (M : Structure.{u}) (N : Structure.{v}) (j : M.Domain → N.Domain)
    (B : M.Domain) : N.Domain → Prop := fun x => ∃ y, M.mem y B ∧ j y = x

def ran (j : M.Domain → N.Domain) : N.Domain → Prop := fun x => ∃ y, j y = x

theorem mem_iff (e : Pe_d (M := M) (N := N) j) (x y : M.Domain) :
    M.mem x y ↔ N.mem (j x) (j y) := by
  let ρ : Env M 2 := ⟨Fin.cases x (fun _ => y), fun _ => y⟩
  exact (Formula.satisfies_mem_iff ρ .newest (.bound 1)).symm.trans
    ((e (.mem .newest (.bound 1)) (by simp [Definitional.Formula.FreeClosed]) ρ).trans
      (Formula.satisfies_mem_iff (image_env_l j ρ) .newest (.bound 1)))

theorem union_iff (e : Pe_d (M := M) (N := N) j) (X a : M.Domain) :
    M.IsUnionOf X a ↔ N.IsUnionOf (j X) (j a) := by
  let ρ : Env M 2 := ⟨Fin.cases X (fun _ => a), fun _ => a⟩
  exact (Formula.satisfies_isUnion_iff ρ .newest (.bound 1)).symm.trans
    ((e _ (by simp -implicitDefEqProofs) ρ).trans
      (Formula.satisfies_isUnion_iff (image_env_l j ρ) .newest (.bound 1)))

theorem le_iff (e : Pe_d (M := M) (N := N) j) (a b : M.Domain) :
    Ft_le_d (M := M) a b ↔ Ft_le_d (M := N) (j a) (j b) := by
  let ρ : Env M 2 := ⟨Fin.cases a (fun _ => b), fun _ => b⟩
  exact (ft_le_sat_l ρ .newest (.bound 1)).symm.trans
    ((e _ (by simp -implicitDefEqProofs) ρ).trans
      (ft_le_sat_l (image_env_l j ρ) .newest (.bound 1)))

/-- Restricting an inverse collapse to a set in its domain produces
exactly the corresponding lower trace. -/
theorem trace_image (e : Pe_d (M := M) (N := N) j) (B : M.Domain) :
    LocalGeneric.trace (ran (M := M) (N := N) j) (members N (j B)) = image M N j B := by
  funext x
  apply propext
  constructor
  · rintro ⟨⟨y, rfl⟩, h⟩
    exact ⟨y, (mem_iff e y B).mpr h, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨⟨y, rfl⟩, (mem_iff e y B).mp hy⟩

/-- Claim 2.15.1 with the untruncated range. -/
theorem seed_image (e : Pe_d (M := M) (N := N) j)
    {a X : M.Domain} (support : M.IsUnionOf X a) :
    LocalGeneric.trace (ran (M := M) (N := N) j) (towerSupport N (j a)) = image M N j X := by
  have heq : towerSupport N (j a) = members N (j X) :=
    funext fun x => propext (((union_iff e X a).mp support x).symm)
  rw [heq, trace_image e]

/-- Claim 2.15.1 with the lower model restricted to B. -/
theorem seed_window (e : Pe_d (M := M) (N := N) j)
    {a X : M.Domain} (support : M.IsUnionOf X a) {B : N.Domain → Prop}
    (below : ∀ x, towerSupport N (j a) x → B x) :
    LocalGeneric.trace (LocalGeneric.trace (ran (M := M) (N := N) j) B)
      (towerSupport N (j a)) = image M N j X := by
  rw [LocalGeneric.trace_nested below, seed_image e support]


/-- Internal version of maximality for towers, where the zero marker
is the carrier P itself. Used only to transport the formula along j. -/
set_predicate TowerMax_d / towerMax_m (P R A) in M :=
  ⟪((∀ p ∈ A, p ∈ P ∧ p ≠ P) ∧
      ∀ p q, p ∈ A → q ∈ A → Cmp_d(P, R, P, p, q) → p = q) ∧
    ∀ q, q ∈ P → q ≠ P → ∃ a ∈ A, Cmp_d(P, R, P, q, a)⟫

private theorem maximal_def (em : Extensional M) (P R A : M.Domain) :
    Maximal M P R P A ↔ TowerMax_d (M := M) P R A := by
  have ext (x y : M.Domain) : (∀ z, M.mem z x ↔ M.mem z y) ↔ x = y :=
    ⟨em.eq_of_same_members x y, by rintro rfl; exact fun _ => Iff.rfl⟩
  simp only [Maximal, Antichain_d, TowerMax_d, ext]

theorem maximal_iff (e : Pe_d (M := M) (N := N) j)
    (em : Extensional M) (en : Extensional N) (P R A : M.Domain) :
    Maximal M P R P A ↔ Maximal N (j P) (j R) (j P) (j A) := by
  let ρ : Env M 3 := ⟨Fin.cases P (Fin.cases R (fun _ => A)), fun _ => A⟩
  rw [maximal_def em, maximal_def en]
  exact (towerMax_sat_l em ρ .newest (.bound 1) (.bound 2)).symm.trans
    ((e _ (by simp -implicitDefEqProofs) ρ).trans
      (towerMax_sat_l en (image_env_l j ρ) .newest (.bound 1) (.bound 2)))

/-- Translate the actual YesMetaZFC order to the trace order on predicates.
Each projected trace is *represented by a member* of the weaker condition. -/
theorem trace_order (h : N.Models KP) (a b : N.Domain) :
    Ft_le_d (M := N) a b ↔
      (∀ x, towerSupport N b x → towerSupport N a x) ∧
      (∀ z, towerMember N a z → towerMember N b (LocalGeneric.trace z (towerSupport N b))) := by
  obtain ⟨X, hx⟩ := KP.exists_union h a
  obtain ⟨Y, hy⟩ := KP.exists_union h b
  constructor
  · intro hab
    obtain ⟨sub, tr⟩ := ft_le_read_l h.1 (a := a) (b := b) (X := X) (Y := Y) hx hy hab
    refine ⟨fun x hb => (hx x).mp (sub x ((hy x).mpr hb)), ?_⟩
    rintro z ⟨t, ht, htz⟩
    obtain ⟨w, hw, htw⟩ := tr t ht
    exact ⟨w, hw, fun x => (htw x).trans (and_congr (htz x) (hy x))⟩
  · rintro ⟨sub, tr⟩
    refine ⟨X, Y, hx, hy, fun x hb => (hx x).mpr (sub x ((hy x).mp hb)), ?_⟩
    intro t ht
    obtain ⟨w, hw, htw⟩ := tr (members N t) ⟨t, ht, fun _ => Iff.rfl⟩
    exact ⟨w, hw, fun x => (htw x).trans (and_congr Iff.rfl (hy x).symm)⟩

/-- This concrete tower is shared with the variable-domain factor
calculation: a label is a collapsed condition, points are points of its
image, and the order is `Ft_le_d` in the collapsed structure. -/
noncomputable def localTower (e : Pe_d (M := M) (N := N) j) (h : N.Models KP)
    (P : M.Domain) : LocalGeneric.Tower {a // M.mem a P} N.Domain where
  support a := towerSupport N (j a.val)
  accepts a := towerMember N (j a.val)
  le a b := Ft_le_d (M := M) a.val b.val
  supported := by
    rintro a z ⟨t, ht, htz⟩ x hx
    exact ⟨t, ht, (htz x).mpr hx⟩
  le_iff := fun {a b} => (le_iff e a.val b.val).trans (trace_order h _ _)

/-- Poveda's original (image of the union) definition of G. -/
def Induced (M : Structure.{u}) (N : Structure.{v}) (j : M.Domain → N.Domain)
    (P a : M.Domain) : Prop :=
  M.mem a P ∧ ∃ X, M.IsUnionOf X a ∧ towerMember N (j a) (image M N j X)

/-- Remark 2.16, both directions, including the truncated lower model. -/
theorem induced_iff_capture (e : Pe_d (M := M) (N := N) j) (m : M.Models KP)
    {P a : M.Domain} (ha : M.mem a P)
    {W : N.Domain → Prop} (below : ∀ x, towerSupport N (j a) x → W x) :
    Induced M N j P a ↔ towerMember N (j a)
      (LocalGeneric.trace (LocalGeneric.trace (ran (M := M) (N := N) j) W)
        (towerSupport N (j a))) := by
  constructor
  · rintro ⟨_, X, hx, ht⟩
    rw [seed_window e hx below]
    exact ht
  · intro ht
    obtain ⟨X, hx⟩ := KP.exists_union m a
    have hu : M.IsUnionOf X a := hx
    rw [seed_window e hu below] at ht
    exact ⟨ha, X, hx, ht⟩

theorem induced_iff_good (e : Pe_d (M := M) (N := N) j)
    (m : M.Models KP) (n : N.Models KP) {P : M.Domain} (a : {a // M.mem a P}) :
    Induced M N j P a.val ↔
      (localTower e n P).good (ran (M := M) (N := N) j) a := by
  change _ ↔ towerMember N (j a.val)
    (LocalGeneric.trace (ran (M := M) (N := N) j) (towerSupport N (j a.val)))
  constructor
  · rintro ⟨_, X, hx, ht⟩
    rw [seed_image e hx]
    exact ht
  · intro ht
    obtain ⟨X, hx⟩ := KP.exists_union m a.val
    have hu : M.IsUnionOf X a.val := hx
    rw [seed_image e hu] at ht
    exact ⟨a.property, X, hx, ht⟩

/-- Claim 2.15.3 at the maximal-antichain level. It is σ(A), not A,
that contains the captured image condition. Membership is reflected. -/
theorem meets_maximal (e : Pe_d (M := M) (N := N) j)
    (m : M.Models KP) (en : Extensional N) {P R : M.Domain}
    {W : N.Domain → Prop}
    (supportLow : ∀ a, M.mem a P → ∀ x, towerSupport N (j a) x → W x)
    (antichainLow : ∀ A, Maximal M P R P A → W (j A))
    (sg : Capture.selfGeneric (towerSupport N) (towerMember N) (members N)
      (Maximal N (j P) (j R) (j P)) (Capture.trace (ran (M := M) (N := N) j) W)) :
    ∀ A, Maximal M P R P A → ∃ a, M.mem a A ∧ Induced M N j P a := by
  intro A hA
  obtain ⟨b, hb, ⟨⟨a, rfl⟩, _⟩, ht⟩ :=
    sg (j A) ((maximal_iff e m.1 en P R A).mp hA) ⟨⟨A, rfl⟩, antichainLow A hA⟩
  have ha := (mem_iff e a A).mpr hb
  have ap := (hA.1.1 a ha).1
  exact ⟨a, ha, (induced_iff_capture e m ap (supportLow a ap)).mpr ht⟩

end UltimateL.CollapseTrace
