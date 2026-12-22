import YesMetaZFC.Model.SetTheory.Structure

/-!
# Poveda, §§2.1–2.2: traces, the cutoff and end extension

All sets, including side conditions, are objects of a YesMetaZFC membership
structure. Neither the cutoff nor the order is an extra field of a condition.
The predicates below are meaningful without a choice of ordered-pair coding.
The rank relation `V β W` is instantiated by the upstream `V_d I β W` in
`PrelimZFC`; it does not refer to a Lean cardinal or a natural-number stage.
-/

namespace UltimateL.Prelim

open YesMetaZFC.SetTheory

universe u

variable (M : Structure.{u})

/-- The full and the countable stationary towers. -/
inductive Kind where
  | full
  | countable

/-- Inclusion in the membership structure. -/
def Sub (X Y : M.Domain) : Prop :=
  ∀ x, M.mem x X → M.mem x Y

/-- T is the internal set representing X ∩ D. -/
def Trace (X D T : M.Domain) : Prop :=
  ∀ x, M.mem x T ↔ M.mem x X ∧ M.mem x D

/-- D is the union of the members of p, hence the tower support. -/
def Support (p D : M.Domain) : Prop :=
  ∀ x, M.mem x D ↔ ∃ z, M.mem z p ∧ M.mem x z

/-- Membership in δ_X = ⋃(X ∩ δ). -/
def Cut (δ X α : M.Domain) : Prop :=
  ∃ β, M.mem β X ∧ M.mem β δ ∧ M.mem α β

/-- A model object representing the cutoff, not an arbitrary upper bound. -/
def IsCut (δ X d : M.Domain) : Prop :=
  ∀ α, M.mem α d ↔ Cut M δ X α

/-- Membership in ⋃{V_β | β ∈ X ∩ δ}. This is precisely V_(sup(X ∩ δ)):
the proof for `V_d` is given in `PrelimZFC`. -/
def Low (δ : M.Domain) (V : M.Domain → M.Domain → Prop) (X x : M.Domain) : Prop :=
  ∃ β, M.mem β X ∧ M.mem β δ ∧ ∃ U, V β U ∧ M.mem x U

/-- Stronger condition first: Y ≤ X iff Y adds nothing below the old cutoff. -/
def EndExt (δ : M.Domain) (V : M.Domain → M.Domain → Prop) (Y X : M.Domain) : Prop :=
  Sub M X Y ∧ ∀ x, Low M δ V X x → M.mem x Y → M.mem x X

/-- Paper p. 3, footnote 4. In particular, capture does not require p ∈ X. -/
def Captures (X p : M.Domain) : Prop :=
  ∃ D T, Support M p D ∧ Trace M X D T ∧ M.mem T p

/-- Shared support/trace order of both towers; compare upstream `Ft_le_d`. -/
def TowerBelow (q p : M.Domain) : Prop :=
  ∃ E D, Support M q E ∧ Support M p D ∧ Sub M D E ∧
    ∀ z, M.mem z q → ∃ t, M.mem t p ∧ Trace M z D t

variable {M} {δ X Y Z A B D E T U W d e p q r : M.Domain}
  {V : M.Domain → M.Domain → Prop}

theorem Sub.refl (M : Structure.{u}) (X : M.Domain) : Sub M X X := fun _ h => h

theorem Sub.trans (h : Sub M X Y) (k : Sub M Y Z) : Sub M X Z :=
  fun x hx => k x (h x hx)

theorem Sub.antisymm (h : Sub M X Y) (k : Sub M Y X) (he : Extensional M) :
    X = Y := he.eq_of_same_members X Y (fun x => ⟨h x, k x⟩)

theorem Trace.unique (h : Trace M X D T) (k : Trace M X D U) (he : Extensional M) :
    T = U := he.eq_of_spec_l h k

theorem Trace.left (h : Trace M X D T) : Sub M T X := fun x hx => ((h x).mp hx).1

theorem Trace.right (h : Trace M X D T) : Sub M T D := fun x hx => ((h x).mp hx).2

theorem Trace.trans (h : Trace M X E T) (k : Trace M T D U) (sub : Sub M D E) :
    Trace M X D U := by
  intro x
  exact (k x).trans ⟨fun hx => ⟨h.left x hx.1, hx.2⟩,
    fun hx => ⟨(h x).mpr ⟨hx.1, sub x hx.2⟩, hx.2⟩⟩

theorem Support.unique (h : Support M p D) (k : Support M p E) (he : Extensional M) :
    D = E := he.eq_of_spec_l h k

theorem Support.point (h : Support M p D) (ht : M.mem T p) : Sub M T D :=
  fun x hx => (h x).mpr ⟨T, ht, hx⟩

theorem IsCut.of_trace (h : Trace M X δ T) (k : Support M T d) : IsCut M δ X d := by
  intro α
  exact (k α).trans ⟨fun ⟨β, hb, ha⟩ => ⟨β, h.left β hb, h.right β hb, ha⟩,
    fun ⟨β, hb, hd, ha⟩ => ⟨β, (h β).mpr ⟨hb, hd⟩, ha⟩⟩

theorem IsCut.unique (h : IsCut M δ X d) (k : IsCut M δ X e) (he : Extensional M) :
    d = e := he.eq_of_spec_l h k

theorem Cut.mono {α} (h : Cut M δ X α) (sub : Sub M X Y) : Cut M δ Y α := by
  obtain ⟨β, hb, hd, ha⟩ := h
  exact ⟨β, sub β hb, hd, ha⟩

theorem IsCut.mono (h : IsCut M δ X d) (k : IsCut M δ Y e) (sub : Sub M X Y) :
    Sub M d e := fun α ha => (k α).mpr (((h α).mp ha).mono sub)

theorem IsCut.trace (h : IsCut M δ X d) (t : Trace M X D T) (sub : Sub M δ D) :
    IsCut M δ T d := by
  intro α
  refine (h α).trans ⟨?_, fun ha => ha.mono t.left⟩
  rintro ⟨β, hx, hd, ha⟩
  exact ⟨β, (t β).mpr ⟨hx, sub β hd⟩, hd, ha⟩

theorem Low.mono {x} (h : Low M δ V X x) (sub : Sub M X Y) : Low M δ V Y x := by
  obtain ⟨β, hb, hd, hu⟩ := h
  exact ⟨β, sub β hb, hd, hu⟩

theorem Low.trace {x} (h : Low M δ V X x) (t : Trace M X D T) (sub : Sub M δ D) :
    Low M δ V T x := by
  obtain ⟨β, hb, hd, hu⟩ := h
  exact ⟨β, (t β).mpr ⟨hb, sub β hd⟩, hd, hu⟩

theorem EndExt.refl (M : Structure.{u}) (δ : M.Domain) (V : M.Domain → M.Domain → Prop)
    (X : M.Domain) : EndExt M δ V X X := ⟨Sub.refl M X, fun _ _ hx => hx⟩

theorem EndExt.trans (zy : EndExt M δ V Z Y) (yx : EndExt M δ V Y X) :
    EndExt M δ V Z X :=
  ⟨yx.1.trans zy.1, fun x hl hz => yx.2 x hl (zy.2 x (hl.mono yx.1) hz)⟩

theorem EndExt.antisymm (yx : EndExt M δ V Y X) (xy : EndExt M δ V X Y)
    (he : Extensional M) : Y = X := xy.1.antisymm yx.1 he

theorem EndExt.eq_low (yx : EndExt M δ V Y X) {x} (hl : Low M δ V X x) :
    M.mem x X ↔ M.mem x Y := ⟨yx.1 x, yx.2 x hl⟩

/-- Definition 2.4 in its symmetric, intersection-equality formulation. -/
theorem endExt_iff : EndExt M δ V Y X ↔
    Sub M X Y ∧ ∀ x, (M.mem x X ∧ Low M δ V X x) ↔ (M.mem x Y ∧ Low M δ V X x) := by
  constructor
  · exact fun h => ⟨h.1, fun x => ⟨fun hx => ⟨h.1 x hx.1, hx.2⟩,
      fun hx => ⟨h.2 x hx.2 hx.1, hx.2⟩⟩⟩
  · exact fun h => ⟨h.1, fun x hl hy => ((h.2 x).mpr ⟨hy, hl⟩).1⟩

/-- Order preservation of restriction, with no assumption that X, Y are models. -/
theorem EndExt.restrict (yx : EndExt M δ V Y X) (tx : Trace M X D T) (ty : Trace M Y D U) :
    EndExt M δ V U T := by
  refine ⟨fun x hx => (ty x).mpr ⟨yx.1 x (tx.left x hx), tx.right x hx⟩, ?_⟩
  intro x hl hu
  exact (tx x).mpr ⟨yx.2 x (hl.mono tx.left) (ty.left x hu), ty.right x hu⟩

/-- A trace covering the relevant low segment is enough to detect end extension. -/
theorem EndExt.of_restrict (ut : EndExt M δ V U T) (tx : Trace M X D T) (ty : Trace M Y D U)
    (sub : Sub M X Y) (dsub : Sub M δ D) (low : ∀ x, Low M δ V X x → M.mem x D) :
    EndExt M δ V Y X := by
  refine ⟨sub, fun x hl hy => tx.left x ?_⟩
  exact ut.2 x (hl.trace tx dsub) ((ty x).mpr ⟨hy, low x hl⟩)

theorem TowerBelow.refl (h : Support M p D) : TowerBelow M p p :=
  ⟨D, D, h, h, Sub.refl M D, fun z hz =>
    ⟨z, hz, fun x => ⟨fun hx => ⟨hx, h.point hz x hx⟩, And.left⟩⟩⟩

theorem TowerBelow.trans (rq : TowerBelow M r q) (qp : TowerBelow M q p)
    (he : Extensional M) : TowerBelow M r p := by
  obtain ⟨A, B, hr, hq, ba, tr⟩ := rq
  obtain ⟨E, D, hq', hp, de, tq⟩ := qp
  cases hq.unique hq' he
  refine ⟨A, D, hr, hp, de.trans ba, ?_⟩
  intro z hz
  obtain ⟨t, ht, hzt⟩ := tr z hz
  obtain ⟨u, hu, htu⟩ := tq t ht
  exact ⟨u, hu, hzt.trans htu de⟩

/-- Capture is upward closed toward weaker tower conditions. -/
theorem Captures.weaken (hq : Captures M X q) (qp : TowerBelow M q p)
    (he : Extensional M) : Captures M X p := by
  obtain ⟨E, T, uq, xt, ht⟩ := hq
  obtain ⟨B, D, uq', up, db, tr⟩ := qp
  cases uq.unique uq' he
  obtain ⟨U, hu, tu⟩ := tr T ht
  exact ⟨D, U, up, xt.trans tu db, hu⟩

/-- Once the support is below the old cutoff, all further end extensions
agree about whether they capture p. -/
theorem EndExt.capture_iff (yx : EndExt M δ V Y X) (he : Extensional M)
    (hp : Support M p D) (low : ∀ x, M.mem x D → Low M δ V X x) :
    Captures M Y p ↔ Captures M X p := by
  have ht (t : M.Domain) : Trace M Y D t ↔ Trace M X D t := by
    constructor
    · intro h x
      exact (h x).trans ⟨fun hx => ⟨yx.2 x (low x hx.2) hx.1, hx.2⟩,
        fun hx => ⟨yx.1 x hx.1, hx.2⟩⟩
    · intro h x
      exact (h x).trans ⟨fun hx => ⟨yx.1 x hx.1, hx.2⟩,
        fun hx => ⟨yx.2 x (low x hx.2) hx.1, hx.2⟩⟩
  constructor
  · rintro ⟨E, T, h, t, mem⟩
    cases hp.unique h he
    exact ⟨D, T, hp, (ht T).mp t, mem⟩
  · rintro ⟨E, T, h, t, mem⟩
    cases hp.unique h he
    exact ⟨D, T, hp, (ht T).mpr t, mem⟩

end UltimateL.Prelim
