import Std

/-!
# Poveda 2.15–2.16: traces and the induced filter

The *labels* `a : C` belong to the collapsed tower. `support a` and
`accepts a` are the support and points of its **image** under σ. Thus an
index below is a point of σ(a), not necessarily itself a member of ran σ.
The order on labels is read off from the image by the tower trace law.
All hypotheses about the ambient model and stationarity are explicit below.
-/

set_option autoImplicit false

namespace UltimateL.LocalGeneric
universe u v w

def trace {D : Type v} (X S : D → Prop) : D → Prop := fun x => X x ∧ S x

theorem trace_nested {D : Type v} {X S R : D → Prop} (sub : ∀ x, R x → S x) :
    trace (trace X S) R = trace X R := by
  funext x
  exact propext ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, sub x h.2⟩, h.2⟩⟩

/-- The condition carrier may be the full or the countable tower. -/
structure Tower (C : Type u) (D : Type v) where
  support : C → D → Prop
  accepts : C → (D → Prop) → Prop
  le : C → C → Prop
  supported : ∀ {a z}, accepts a z → ∀ {x}, z x → support a x
  le_iff : ∀ {a b}, le a b ↔ (∀ x, support b x → support a x) ∧
    (∀ z, accepts a z → accepts b (trace z (support b)))

namespace Tower
variable {C : Type u} {D : Type v} (T : Tower C D)

def seed (X : D → Prop) (a : C) : D → Prop := trace X (T.support a)
def good (X : D → Prop) (a : C) : Prop := T.accepts a (T.seed X a)
def restrict (a : C) (z : D → Prop) : D → Prop := trace z (T.support a)

structure IsFilter (X : D → Prop) : Prop where
  nonempty : ∃ a, T.good X a
  upward : ∀ {a b}, T.good X a → T.le a b → T.good X b
  directed : ∀ {a b}, T.good X a → T.good X b → ∃ c, T.good X c ∧ T.le c a ∧ T.le c b

theorem restrict_eq {a : C} {z : D → Prop} (hz : T.accepts a z) :
    T.restrict a z = z := by
  funext x
  exact propext ⟨And.left, fun hx => ⟨hx, T.supported hz hx⟩⟩

theorem le_refl (a : C) : T.le a a := by
  refine T.le_iff.mpr ⟨fun _ hx => hx, ?_⟩
  intro z hz
  change T.accepts a (T.restrict a z)
  rw [T.restrict_eq hz]
  exact hz

theorem le_trans {c b a : C} (hcb : T.le c b) (hba : T.le b a) : T.le c a := by
  obtain ⟨scb, fcb⟩ := T.le_iff.mp hcb
  obtain ⟨sba, fba⟩ := T.le_iff.mp hba
  refine T.le_iff.mpr ⟨fun x hx => scb x (sba x hx), ?_⟩
  intro z hz
  have h := fba _ (fcb _ hz)
  rw [trace_nested sba] at h
  exact h

theorem seed_restrict {X : D → Prop} {c a : C} (h : T.le c a) :
    T.restrict a (T.seed X c) = T.seed X a :=
  trace_nested (T.le_iff.mp h).1

theorem good_upward {X : D → Prop} {c a : C} (hc : T.good X c) (h : T.le c a) :
    T.good X a := by
  have e : T.accepts a (T.restrict a (T.seed X c)) := (T.le_iff.mp h).2 _ hc
  rw [T.seed_restrict h] at e
  exact e

/-- Point set of the image σ(a); precomposition goes from stronger to weaker. -/
def Index (a : C) := {z : D → Prop // T.accepts a z}

def project {c a : C} (h : T.le c a) (i : T.Index c) : T.Index a :=
  ⟨T.restrict a i.val, (T.le_iff.mp h).2 _ i.property⟩

def point {X : D → Prop} {a : C} (ha : T.good X a) : T.Index a := ⟨T.seed X a, ha⟩

theorem project_point {X : D → Prop} {c a : C} (h : T.le c a)
    (hc : T.good X c) (ha : T.good X a) :
    T.project h (T.point hc) = T.point ha :=
  Subtype.ext (T.seed_restrict h)

theorem project_refl {a : C} (i : T.Index a) : T.project (T.le_refl a) i = i :=
  Subtype.ext (T.restrict_eq i.property)

theorem project_comp {c b a : C} (hcb : T.le c b) (hba : T.le b a) (i : T.Index c) :
    T.project hba (T.project hcb i) = T.project (T.le_trans hcb hba) i :=
  Subtype.ext (trace_nested (T.le_iff.mp hba).1)

end Tower
end UltimateL.LocalGeneric
