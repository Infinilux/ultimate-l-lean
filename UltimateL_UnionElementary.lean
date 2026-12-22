import UltimateL_SideFacts
import UltimateL_SideClosed
import YesMetaZFC.Model.Forcing.Extension.GenericSet
import YesMetaZFC.SetTheory.Stationary.CountableMeet

/-!
# The actual union of the generic models

We transport the two-relation algebra on a ground set to the old copy
of that set in a forcing extension. We do not identify the latter with
the extension's own rank of the same height. Elementarity means all
standard finite formulas. The quotient extension contains the union as
an actual object, even though the filter K is external to the ground.
-/

namespace UltimateL.CoveringInternal

open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Prelim
open UltimateL.CaptureModel

universe u v
variable {M : Structure.{u}} {N : Structure.{v}}
  {X A B s : M.Domain} {r : M.Domain → M.Domain → Prop}

/-- Variables: candidate for ⋃s, s. -/
def unionFormula : Form 2 :=
  let rhs : Form 3 := .ex (.conj (.mem 0 3) (.mem 1 0))
  .neg (.ex (.neg (.conj (.neg (.conj (.mem 0 1) (.neg rhs)))
    (.neg (.conj rhs (.neg (.mem 0 1)))))))

theorem union_sat (tr : M.TransitiveSet A) (sa : M.mem s A) (ba : M.mem B A) :
    Sat M r A unionFormula (Prelim.push B (fun _ => s)) ↔ M.IsUnionOf B s := by
  have raw : Sat M r A unionFormula (Prelim.push B (fun _ => s)) ↔
      ¬ ∃ x, M.mem x A ∧ ¬ ((¬ (M.mem x B ∧ ¬ ∃ y, M.mem y A ∧ M.mem y s ∧ M.mem x y)) ∧
        ¬ ((∃ y, M.mem y A ∧ M.mem y s ∧ M.mem x y) ∧ ¬ M.mem x B)) := by
    simp only [unionFormula, Sat]
    rfl
  rw [raw]
  constructor
  · intro h x
    constructor
    · intro xb
      apply Classical.byContradiction
      intro miss
      exact h ⟨x, tr B ba x xb, fun bad => bad.1 ⟨xb,
        fun ⟨y, _, ys, xy⟩ => miss ⟨y, ys, xy⟩⟩⟩
    · rintro ⟨y, ys, xy⟩
      have ya := tr s sa y ys
      exact Classical.byContradiction fun miss =>
        h ⟨x, tr y ya x xy, fun bad => bad.2 ⟨⟨y, ya, ys, xy⟩, miss⟩⟩
  · rintro h ⟨x, _, bad⟩
    refine bad ⟨?_, ?_⟩
    · rintro ⟨xb, miss⟩
      obtain ⟨y, ys, xy⟩ := (h x).mp xb
      exact miss ⟨y, tr s sa y ys, ys, xy⟩
    · rintro ⟨⟨y, _, ys, xy⟩, miss⟩
      exact miss ((h x).mpr ⟨y, ys, xy⟩)

theorem union_mem (he : Extensional M) (tr : M.TransitiveSet A) (hx : Elem M r A X)
    (sx : M.mem s X) (ba : M.mem B A) (un : M.IsUnionOf B s) : M.mem B X := by
  have sa := hx.1 s sx
  refine mem_of_definable hx ⟨1, unionFormula, fun _ => s, fun _ => sx,
    ba, (union_sat tr sa ba).mpr un, ?_⟩
  exact fun y hy h => he.eq_of_spec_l ((union_sat tr sa hy).mp h) un

variable (C : M.Models ZFC) {a : Parameters M} {P R : M.Domain} {K : M.Domain → Prop}
local notation "Z" => ZFC.models_zf_l C
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))

/-- Fineness makes V_Θ the union of the named family P_δ(V_Θ).
This supplies a formula defining V_Θ without assuming closure of
the submodel under the full rank hierarchy. -/
theorem theta_union (data : a.Data I) : M.IsUnionOf a.thetaRank a.smallPower := by
  intro x
  constructor
  · intro hx
    obtain ⟨T, ht, cone⟩ := data.measureData.fine x hx
    obtain ⟨y, hy⟩ := data.measureData.ultra.2.1 T ht
    exact ⟨y, (cone y).mp hy⟩
  · rintro ⟨y, hy, xy⟩
    exact ((data.measureData.space y).mp hy).1 x xy

theorem theta_mem (data : a.Data I) (hx : a.HighCond I X) :
    M.mem a.thetaRank X := by
  have un := theta_union C data
  have sx := hx.2.1 a.smallPower (by simp [Parameters.highNames])
  exact union_mem Z.1 (v_transitive_l I data.highRank) hx.1 sx
    (ft_support_rank_l I Z data.highRank (hx.1.1 _ sx) un) un

/-- Directedness is used to place the finitely many ground parameters
in one and the same internally elementary condition. -/
theorem tuple_in_one_on (side : SideFacts C a P R) (gen : Generic_d M P R P K)
    {n : Nat} (b : Fin n → M.Domain) (hb : ∀ i, unionK M K (b i)) :
    ∃ X, K X ∧ ∀ i, M.mem (b i) X := by
  induction n with
  | zero =>
    obtain ⟨p, hp⟩ := gen.inhabited
    exact ⟨p, hp, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨X, hx, b0⟩ := hb 0
    obtain ⟨Y, hy, rest⟩ := ih (fun i => b i.succ) (fun i => hb i.succ)
    obtain ⟨L, hl, lx, ly⟩ := gen.directed X Y hx hy
    exact ⟨L, hl, Fin.cases (((side.order L X).mp lx).2.2.1 _ b0)
      (fun i => ((side.order L Y).mp ly).2.2.1 _ (rest i))⟩

theorem tuple_in_one (side : Side a I P R) (gen : Generic_d M P R P K)
    {n : Nat} (b : Fin n → M.Domain) (hb : ∀ i, unionK M K (b i)) :
    ∃ X, K X ∧ ∀ i, M.mem (b i) X :=
  tuple_in_one_on C (side.facts C) gen b hb

/-- Set-valued realization of ⋃K under the inclusion e. -/
def RealizesUnion (M : Structure.{u}) (N : Structure.{v}) (e : M.Domain → N.Domain)
    (K : M.Domain → Prop) (U : N.Domain) : Prop :=
  ∀ x, N.mem x U ↔ ∃ y, unionK M K y ∧ e y = x

def imageRel (M : Structure.{u}) (N : Structure.{v}) (e : M.Domain → N.Domain)
    (r : M.Domain → M.Domain → Prop) (x y : N.Domain) : Prop :=
  ∃ v w, e v = x ∧ e w = y ∧ r v w

section Transfer
variable {e : M.Domain → N.Domain}
    (inj : Function.Injective e)
    (full : ∀ a y, N.mem y (e a) ↔ ∃ c, M.mem c a ∧ e c = y)
    {U Y : N.Domain}
include inj full

theorem sat_image (r : M.Domain → M.Domain → Prop) (A : M.Domain)
    {n : Nat} (φ : Form n) (b : Fin n → M.Domain) :
    Sat N (imageRel M N e r) (e A) φ (fun i => e (b i)) ↔ Sat M r A φ b := by
  induction φ with
  | eq i j => simp only [Sat, inj.eq_iff]
  | mem i j => simp only [Sat, image_member_l e inj full]
  | rel i j =>
    simp only [Sat, imageRel]
    constructor
    · rintro ⟨v, w, hv, hw, h⟩
      exact inj hv ▸ inj hw ▸ h
    · exact fun h => ⟨b i, b j, rfl, rfl, h⟩
  | neg φ ih => simp only [Sat, ih]
  | conj φ ψ ih jh => simp only [Sat, ih, jh]
  | ex φ ih =>
    rw [Sat, Sat]
    have sub (x : M.Domain) : Prelim.push (e x) (fun i => e (b i)) =
        (fun i => e (Prelim.push x b i)) := by
      funext i
      refine Fin.cases rfl (fun j => ?_) i
      simp only [push_succ]
    constructor
    · rintro ⟨y, hy, h⟩
      obtain ⟨x, hx, rfl⟩ := (full A y).mp hy
      rw [sub x] at h
      exact ⟨x, hx, (ih _).mp h⟩
    · rintro ⟨x, hx, h⟩
      refine ⟨e x, (image_member_l e inj full).mpr hx, ?_⟩
      rw [sub x]
      exact (ih _).mpr h

theorem elem_image (hx : Elem M r A X) : Elem N (imageRel M N e r) (e A) (e X) := by
  refine ⟨(image_subset_iff_l e inj full).mpr hx.1, ?_⟩
  intro n φ a ha
  obtain ⟨b, hb⟩ := Classical.axiomOfChoice (fun i => (full X (a i)).mp (ha i))
  have eq : a = fun i => e (b i) := funext fun i => (hb i).2.symm
  rw [eq, sat_image inj full, sat_image inj full]
  exact hx.2 φ b (fun i => (hb i).1)

theorem elementary_union_on (side : SideFacts C a P R) (gen : Generic_d M P R P K)
    (hU : RealizesUnion M N e K U) :
    Elem N (imageRel M N e a.relation) (e a.high) U := by
  have sub : Sub N U (e a.high) := by
    intro x hx
    obtain ⟨y, ⟨p, hp, yp⟩, rfl⟩ := (hU x).mp hx
    exact (image_member_l e inj full).mpr ((side.sound p (gen.proper p hp).1).1.1 y yp)
  apply (tarskiVaught _ _ _ _ sub).mpr
  intro n φ b hb witness
  obtain ⟨v, hv⟩ := Classical.axiomOfChoice (fun i => (hU (b i)).mp (hb i))
  obtain ⟨X, kx, bx⟩ := tuple_in_one_on C side gen v (fun i => (hv i).1)
  have ex := elem_image inj full (side.sound X (gen.proper X kx).1).1
  obtain ⟨y, hy, sy⟩ := (tarskiVaught _ _ _ _ ex.1).mp ex φ b
    (fun i => (full X (b i)).mpr ⟨v i, bx i, (hv i).2⟩) witness
  obtain ⟨t, tx, rfl⟩ := (full X y).mp hy
  exact ⟨e t, (hU _).mpr ⟨t, ⟨X, kx, tx⟩, rfl⟩, sy⟩

theorem elementary_union (side : Side a I P R) (gen : Generic_d M P R P K)
    (hU : RealizesUnion M N e K U) :
    Elem N (imageRel M N e a.relation) (e a.high) U :=
  elementary_union_on C inj full (side.facts C) gen hU

theorem elementary_middle_on (data : a.Data I) (side : SideFacts C a P R)
    (gen : Generic_d M P R P K) (hU : RealizesUnion M N e K U) (hy : Trace N U (e a.thetaRank) Y) :
    Elem N (imageRel M N e a.relation) (e a.thetaRank) Y := by
  obtain ⟨p, hp⟩ := gen.inhabited
  have hx := side.sound p (gen.proper p hp).1
  have thetaX := theta_mem C data hx
  have thetaA := hx.1.1 _ thetaX
  exact (elementary_union_on C inj full side gen hU).trace
    ((image_subset_iff_l e inj full).mpr ((v_transitive_l I data.highRank).memberSubset thetaA))
    ((hU _).mpr ⟨_, ⟨p, hp, thetaX⟩, rfl⟩) hy

theorem elementary_middle (data : a.Data I) (side : Side a I P R)
    (gen : Generic_d M P R P K) (hU : RealizesUnion M N e K U) (hy : Trace N U (e a.thetaRank) Y) :
    Elem N (imageRel M N e a.relation) (e a.thetaRank) Y :=
  elementary_middle_on C inj full data (side.facts C) gen hU hy

omit inj in
theorem transitive_image (tr : M.TransitiveSet A) : N.TransitiveSet (e A) := by
  intro x hx y hy
  obtain ⟨u, hu, rfl⟩ := (full A x).mp hx
  obtain ⟨v, hv, rfl⟩ := (full u y).mp hy
  exact (full A _).mpr ⟨v, tr u hu v hv, rfl⟩

end Transfer

local notation "E" => extension_l M (ZFC.models_zf_l C) P R P K

/-- Realization is *proved* in the upstream quotient extension via the
canonical name of K and union in the extension. -/
theorem quotient_union_on (side : SideFacts C a P R) (gen : Generic_d M P R P K)
    (e : M.Domain → (E).Domain)
    (full : ∀ a y, (E).mem y (e a) ↔ ∃ c, M.mem c a ∧ e c = y)
    (ground : ∀ x, Gval_d M P R P K x (e x)) :
    ∃ U, RealizesUnion M E e K U := by
  have O := side.forcing
  obtain ⟨H, members, _⟩ := gen.value_set_l Z O e ground
  obtain ⟨U, un⟩ := KP.exists_union (ZF.modelsKP (preserves_zf_l O Z gen)) H
  refine ⟨U, ?_⟩
  intro x
  rw [un x]
  constructor
  · rintro ⟨Y, hy, xy⟩
    obtain ⟨p, hp, rfl⟩ := (members Y).mp hy
    obtain ⟨y, yp, rfl⟩ := (full p x).mp xy
    exact ⟨y, ⟨p, hp, yp⟩, rfl⟩
  · rintro ⟨y, ⟨p, hp, yp⟩, rfl⟩
    exact ⟨e p, (members _).mpr ⟨p, hp, rfl⟩, (full p _).mpr ⟨y, yp, rfl⟩⟩

theorem quotient_union (side : Side a I P R) (gen : Generic_d M P R P K)
    (e : M.Domain → (E).Domain)
    (full : ∀ a y, (E).mem y (e a) ↔ ∃ c, M.mem c a ∧ e c = y)
    (ground : ∀ x, Gval_d M P R P K x (e x)) :
    ∃ U, RealizesUnion M E e K U :=
  quotient_union_on C (side.facts C) gen e full ground

end UltimateL.CoveringInternal
