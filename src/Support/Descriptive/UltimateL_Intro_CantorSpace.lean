import UltimateL_Intro_Baire
import YesMetaZFC.SetTheory.IndexedChoice
import YesMetaZFC.SetTheory.RelationChain

/-!
# Cantor space and tail flips in an arbitrary model

We use subsets of the model's ω as points. A cylinder specifies
membership below some n ∈ ω. All open families and cylinders below are
actual sets of the model, even when its natural numbers are nonstandard.
-/

namespace UltimateL.Intro.Category
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Descriptive
universe u
variable {M : Structure.{u}} {w X T n m x y z C U D : M.Domain}

set_predicate Agree / agree_m (n x y) in M :=
  ⟪∀ i ∈ n, i ∈ x ↔ i ∈ y⟫

set_predicate Cylinder / cylinder_m (X n x C) in M :=
  ⟪∀ y, y ∈ C ↔ y ∈ X ∧ Agree(n,x,y)⟫

set_predicate Basic / basic_m (w X C) in M :=
  ⟪∃ n ∈ w, ∃ x ∈ X, Cylinder(X,n,x,C)⟫

set_predicate IsOpen / isOpen_m (w X U) in M :=
  ⟪∀ x ∈ U, ∃ n ∈ w, ∀ y ∈ X, Agree(n,x,y) → y ∈ U⟫

/-- Flip every coordinate outside n. -/
set_predicate Flip / flip_m (w n x y) in M :=
  ⟪∀ i ∈ w, i ∈ y ↔ (i ∈ n ↔ i ∈ x)⟫

def CantorSpace (M : Structure) (w X T : M.Domain) : Prop :=
  M.IsOmega w ∧ M.IsPowerSetOf X w ∧
  ∀ U, M.mem U T ↔ M.MemberSubset U X ∧ IsOpen (M := M) w X U

theorem space_exists (Z : M.Models ZF) (hw : M.IsOmega w) :
    ∃ X T, CantorSpace M w X T := by
  obtainₛ X, hx := ⟪𝒫(w)⟫
  obtainₛ T, ht := ⟪U ∈ 𝒫(X) | IsOpen(w,X,U)⟫
  exact ⟨X, T, hw, hx, ht⟩

theorem Agree.refl (n x : M.Domain) : Agree (M := M) n x x := fun _ _ => Iff.rfl

theorem Agree.symm (h : Agree (M := M) n x y) : Agree (M := M) n y x :=
  fun i hi => (h i hi).symm

theorem Agree.trans (h : Agree (M := M) n x y) (k : Agree (M := M) n y z) :
    Agree (M := M) n x z := fun i hi => (h i hi).trans (k i hi)

theorem Agree.mono (h : Agree (M := M) n x y) (s : M.MemberSubset m n) :
    Agree (M := M) m x y := fun i hi => h i (s i hi)

theorem Flip.symm (h : Flip (M := M) w n x y) : Flip (M := M) w n y x := by
  intro i hi
  rw [h i hi]
  by_cases h' : M.mem i n <;> simp [h']

theorem Flip.agree (h : Flip (M := M) w n x y) (s : M.MemberSubset n w) :
    Agree (M := M) n x y := by
  intro i hi
  rw [h i (s i hi)]
  simp [hi]

theorem Flip.isometry {a b : M.Domain} (hx : Flip (M := M) w n x a)
    (hy : Flip (M := M) w n y b) (s : M.MemberSubset m w) (eq : Agree (M := M) m x y) :
    Agree (M := M) m a b := by
  intro i hi
  rw [hx i (s i hi), hy i (s i hi), eq i hi]

theorem Cylinder.center (h : Cylinder (M := M) X n x C) (hx : M.mem x X) : M.mem x C :=
  (h x).mpr ⟨hx, Agree.refl n x⟩

theorem Cylinder.sub (h : Cylinder (M := M) X n x C) : M.MemberSubset C X :=
  fun y hy => ((h y).mp hy).1

theorem cylinder_exists (Z : M.Models ZF) (X n x : M.Domain) :
    ∃ C, Cylinder (M := M) X n x C := by
  obtainₛ C, hc := ⟪y ∈ X | Agree(n,x,y)⟫
  exact ⟨C, hc⟩

theorem Basic.sub (h : Basic (M := M) w X C) : M.MemberSubset C X := by
  obtain ⟨_, _, _, _, h⟩ := h
  exact Cylinder.sub h

theorem Basic.nonempty (h : Basic (M := M) w X C) : ∃ x, M.mem x C := by
  obtain ⟨_, _, x, hx, h⟩ := h
  exact ⟨x, Cylinder.center h hx⟩

variable (Z : M.Models ZF) (space : CantorSpace M w X T)
include Z space

theorem bounded {n} (hn : M.mem n w) : M.MemberSubset n w :=
  (space.1.isOrdinal (ZF.modelsKP Z)).transitive _ hn

theorem longer (hn : M.mem n w) (hm : M.mem m w) :
    ∃ l, M.mem l w ∧ M.MemberSubset n l ∧ M.MemberSubset m l := by
  have wo := space.1.isOrdinal (ZF.modelsKP Z)
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (wo.mem hn) (wo.mem hm) with rfl | lt | gt
  · exact ⟨_, hn, fun _ => id, fun _ => id⟩
  · exact ⟨_, hm, (wo.mem hm).transitive _ lt, fun _ => id⟩
  · exact ⟨_, hn, fun _ => id, (wo.mem hn).transitive _ gt⟩

theorem flip_exists (n x : M.Domain) : ∃ y, M.mem y X ∧ Flip (M := M) w n x y := by
  obtainₛ y, hy := ⟪i ∈ w | i ∈ n ↔ i ∈ x⟫
  exact ⟨y, (space.2.1 y).mpr fun i hi => ((hy i).mp hi).1,
    fun i hi => (hy i).trans (and_iff_right hi)⟩

theorem topology : Topology (M := M) X T := by
  have read := space.2.2
  refine ⟨⟨?_, fun U hu => ((read U).mp hu).1, ?_⟩, ?_⟩
  · obtain ⟨e, _, he⟩ := space.1.1.1
    exact (read X).mpr ⟨fun _ => id, fun _ _ => ⟨e, he, fun _ h _ => h⟩⟩
  · intro U hu V hv
    obtainₛ W, hw := ⟪x ∈ U | x ∈ V⟫
    obtain ⟨ux, uo⟩ := (read U).mp hu
    obtain ⟨_, vo⟩ := (read V).mp hv
    refine ⟨W, (read W).mpr ⟨fun x hx => ux x ((hw x).mp hx).1, ?_⟩, fun x _ => hw x⟩
    intro x hx
    obtain ⟨a, b⟩ := (hw x).mp hx
    obtain ⟨n, hn, du⟩ := uo x a
    obtain ⟨m, hm, dv⟩ := vo x b
    obtain ⟨l, hl, nl, ml⟩ := longer Z space hn hm
    exact ⟨l, hl, fun y hy eq => (hw y).mpr
      ⟨du y hy (eq.mono nl), dv y hy (eq.mono ml)⟩⟩
  · intro S sub
    obtainₛ W, hw := ⟪⋃S⟫
    refine ⟨W, (read W).mpr ⟨?_, ?_⟩, fun x _ => hw x⟩
    · intro x hx
      obtain ⟨U, hu, h⟩ := (hw x).mp hx
      exact ((read U).mp (sub U hu)).1 x h
    · intro x hx
      obtain ⟨U, hu, h⟩ := (hw x).mp hx
      obtain ⟨n, hn, du⟩ := ((read U).mp (sub U hu)).2 x h
      exact ⟨n, hn, fun y hy eq => (hw y).mpr ⟨U, hu, du y hy eq⟩⟩

omit Z in
theorem basic_open (h : Basic (M := M) w X C) : M.mem C T := by
  refine (space.2.2 C).mpr ⟨h.sub, ?_⟩
  obtain ⟨n, hn, a, _, h⟩ := h
  exact fun x hx => ⟨n, hn, fun y hy eq =>
    (h y).mpr ⟨hy, (((h x).mp hx).2).trans eq⟩⟩

theorem refine_dense (h : Basic (M := M) w X C) (hd : M.mem D T) (d : Dense (M := M) T D) :
    ∃ n, M.mem n w ∧ ∃ x, M.mem x X ∧
      ∀ y, M.mem y X → Agree (M := M) n x y → M.mem y C ∧ M.mem y D := by
  obtain ⟨a, ha⟩ := h.nonempty
  have hc := basic_open space h
  obtain ⟨x, hx, hy⟩ := d C hc a ha
  obtain ⟨n, hn, inC⟩ := ((space.2.2 _).mp hc).2 x hx
  obtain ⟨m, hm, inD⟩ := ((space.2.2 _).mp hd).2 x hy
  obtain ⟨l, hl, nl, ml⟩ := longer Z space hn hm
  exact ⟨l, hl, x, h.sub _ hx, fun y h' eq => ⟨inC _ h' (eq.mono nl), inD _ h' (eq.mono ml)⟩⟩

/-- Refine a nonempty cylinder so that both x and its prescribed tail
flip are in D, uniformly for every x in the resulting cylinder. -/
theorem refine_twice (n : M.Domain) (h : Basic (M := M) w X C)
    (hd : M.mem D T) (d : Dense (M := M) T D) :
    ∃ B, Basic (M := M) w X B ∧ M.MemberSubset B C ∧ M.MemberSubset B D ∧
      ∀ x, M.mem x B → ∀ y, M.mem y X → Flip (M := M) w n x y → M.mem y D := by
  obtain ⟨m, hm, a, _, good⟩ := refine_dense Z space h hd d
  obtain ⟨b, hb, ab⟩ := flip_exists Z space n a
  obtain ⟨V, hv⟩ := cylinder_exists Z X m b
  have openV := basic_open space (C := V) ⟨m, hm, b, hb, hv⟩
  obtain ⟨y, hy, yd⟩ := d V openV b (hv.center hb)
  obtain ⟨_, by'⟩ := (hv y).mp hy
  obtain ⟨l, hl, near⟩ := ((space.2.2 D).mp hd).2 y yd
  obtain ⟨k, hk, mk, lk⟩ := longer Z space hm hl
  obtain ⟨x, hx, yx'⟩ := flip_exists Z space n y
  have ax := ab.symm.isometry yx' (bounded Z space hm) by'
  obtain ⟨B, hB⟩ := cylinder_exists Z X k x
  have sub (z) (hz : M.mem z B) :=
    good z ((hB z).mp hz).1 (ax.trans (((hB z).mp hz).2.mono mk))
  refine ⟨B, ⟨k, hk, x, hx, hB⟩, fun z hz => (sub z hz).1, fun z hz => (sub z hz).2, ?_⟩
  exact fun z hz t ht flip =>
    near t ht (yx'.symm.isometry flip (bounded Z space hl) (((hB z).mp hz).2.mono lk))

end UltimateL.Intro.Category
