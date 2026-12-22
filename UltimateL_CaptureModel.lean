import UltimateL_PrelimElem
import UltimateL_Capture

/-!
# YesMetaZFC realization of the predicate-level calculations

No assumption that the membership structure is transitive or ω-standard is
used here. Elementarity is for the standard finite formulas in PrelimElem.
A model set and its external collection of members are always distinguished.
-/

namespace UltimateL.CaptureModel
open YesMetaZFC.SetTheory
open UltimateL.Prelim
open UltimateL.Capture

universe u
variable (M : Structure.{u})

def members (X : M.Domain) : Region M.Domain := fun x => M.mem x X

def rankWindow (V : M.Domain → M.Domain → Prop) (β : M.Domain) :
    Region M.Domain := fun x => ∃ W, V β W ∧ M.mem x W

def towerSupport (p : M.Domain) : Region M.Domain :=
  fun x => ∃ z, M.mem z p ∧ M.mem x z

def towerMember (p : M.Domain) (Z : Region M.Domain) : Prop :=
  ∃ t, M.mem t p ∧ ∀ x, M.mem x t ↔ Z x

/-- External family carried by an internal family object D. -/
def models (D : M.Domain) : Family M.Domain :=
  fun Y => ∃ X, M.mem X D ∧ Y = members M X

def DirectedOn (δ : M.Domain) (V : M.Domain → M.Domain → Prop) (D : M.Domain) : Prop :=
  ∀ X, M.mem X D → ∀ Z, M.mem Z D →
    ∃ W, M.mem W D ∧ EndExt M δ V W X ∧ EndExt M δ V W Z

variable {M} {δ D A B X Y J p S : M.Domain}
    {V r : M.Domain → M.Domain → Prop}

theorem endExt_iff :
    endExt (members M δ) (rankWindow M V) (members M Y) (members M X) ↔
      EndExt M δ V Y X := Iff.rfl

theorem members_trace (t : Trace M X B J) :
    members M J = trace (members M X) (members M B) :=
  funext fun x => propext (t x)

theorem captures_iff (hS : Support M p S) :
    captures (towerSupport M) (towerMember M) (members M X) p ↔
      M.mem p X ∧ Captures M X p := by
  constructor
  · rintro ⟨hx, t, ht, hs⟩
    refine ⟨hx, S, t, hS, ?_, ht⟩
    intro x
    exact (hs x).trans ⟨fun h => ⟨h.1, (hS x).mpr h.2⟩,
      fun h => ⟨h.1, (hS x).mp h.2⟩⟩
  · rintro ⟨hx, D, t, hd, hxt, ht⟩
    refine ⟨hx, t, ht, ?_⟩
    intro x
    exact (hxt x).trans ⟨fun h => ⟨h.1, (hd x).mp h.2⟩,
      fun h => ⟨h.1, (hd x).mpr h.2⟩⟩

theorem DirectedOn.to_external (h : DirectedOn M δ V D) :
    directed (members M δ) (rankWindow M V) (models M D) := by
  rintro _ ⟨X, hx, rfl⟩ _ ⟨Y, hy, rfl⟩
  obtain ⟨W, hw, wx, wy⟩ := h X hx Y hy
  exact ⟨members M W, ⟨W, hw, rfl⟩, wx, wy⟩

theorem union_members (un : Support M D J) :
    members M J = unionOf (models M D) := by
  funext x
  apply propext
  constructor
  · intro hx
    obtain ⟨X, hd, hX⟩ := (un x).mp hx
    exact ⟨members M X, ⟨X, hd, rfl⟩, hX⟩
  · rintro ⟨_, ⟨X, hd, rfl⟩, hx⟩
    exact (un x).mpr ⟨X, hd, hx⟩

/-- No unverified lower-bound condition is introduced. -/
theorem DirectedOn.bound (h : DirectedOn M δ V D) (un : Support M D J)
    (hx : M.mem X D) : EndExt M δ V J X := by
  apply endExt_iff.mp
  rw [union_members un]
  exact union_endExt h.to_external (show models M D (members M X) from ⟨X, hx, rfl⟩)

theorem DirectedOn.tuple (h : DirectedOn M δ V D) (ne : ∃ X, M.mem X D)
    (un : Support M D J) {n : Nat} (a : Fin n → M.Domain)
    (ha : ∀ i, M.mem (a i) J) :
    ∃ X, M.mem X D ∧ ∀ i, M.mem (a i) X := by
  obtain ⟨Z, hz⟩ := ne
  have hne : ∃ X, models M D X := ⟨members M Z, Z, hz, rfl⟩
  have hmem : ∀ i, unionOf (models M D) (a i) := by
    rw [← union_members un]
    exact ha
  obtain ⟨_, ⟨X, hx, rfl⟩, ht⟩ := finite_in_one h.to_external hne a hmem
  exact ⟨X, hx, ht⟩

/-- Genuine Tarski–Vaught for a directed union. In particular `Elem` of the
union is a conclusion, not an input certificate or a closure convention. -/
theorem DirectedOn.elementary_union (h : DirectedOn M δ V D)
    (ne : ∃ X, M.mem X D) (un : Support M D J)
    (all : ∀ X, M.mem X D → Elem M r A X) : Elem M r A J := by
  have subJA : Sub M J A := by
    intro x hx
    obtain ⟨X, hd, ht⟩ := (un x).mp hx
    exact (all X hd).1 x ht
  apply (tarskiVaught M r A J subJA).mpr
  intro n φ a ha hex
  obtain ⟨X, hd, haX⟩ := h.tuple ne un a ha
  have e := all X hd
  obtain ⟨x, hx, hs⟩ := (tarskiVaught M r A X e.1).mp e φ a haX hex
  exact ⟨x, (un x).mpr ⟨X, hd, hx⟩, hs⟩

end UltimateL.CaptureModel
