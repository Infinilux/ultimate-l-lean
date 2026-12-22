import UltimateL_Factor

/-!
# Lemma 2.17, full-tower decoder

A segment's order type is specified by a predecessor recursion. We do not
assume the equation otp(σ“ξ) = ξ: it follows from a trace representation,
preservation of membership, and uniqueness of the recursion. The local
enumerations and their admissibility in the collapsed model still need to be
provided by the covering/elementarity argument.
-/

set_option autoImplicit false
namespace UltimateL.FullCoding
open UltimateL.LocalGeneric UltimateL.Factor YesMetaZFC.SetTheory
universe u v w

variable {C : Type u} {D : Type v} {V : Structure.{w}} {A : V.Domain}
  {T : Tower C D} {X : D → Prop}

/-- For a well-order on z, this says the order type is I. More generally,
it asserts the existence of an exact transitive collapse with image I. -/
def HasType (V : Structure.{w}) (r : D → D → Prop) (z : D → Prop) (I : V.Domain) : Prop :=
  ∃ π : Subtype z → V.Domain,
    (∀ y, V.mem y I ↔ ∃ i, π i = y) ∧
    ∀ i y, V.mem y (π i) ↔ ∃ j, r j.val i.val ∧ π j = y

theorem unique (wf : WellFounded V.mem) (ext : Extensional V)
    {r : D → D → Prop} {z : D → Prop} {I J : V.Domain}
    (p : HasType V r z I) (q : HasType V r z J) : I = J := by
  obtain ⟨π, hp, cp⟩ := p
  obtain ⟨ρ, hq, cq⟩ := q
  have wz : WellFounded (fun i j : Subtype z => r i.val j.val) :=
    Subrelation.wf (fun {i j} h => (cp j (π i)).mpr ⟨i, h, rfl⟩) (InvImage.wf π wf)
  have eq : π = ρ := by
    funext i
    refine wz.induction (C := fun j => π j = ρ j) i ?_
    intro j ih
    apply ext.eq_of_same_members
    intro y
    rw [cp j y, cq j y]
    exact ⟨fun ⟨k, hk, e⟩ => ⟨k, hk, (ih k hk).symm.trans e⟩,
      fun ⟨k, hk, e⟩ => ⟨k, hk, (ih k hk).trans e⟩⟩
  apply ext.eq_of_same_members
  intro y
  rw [hp y, hq y, eq]

/-- In particular, take z to be the image σ“ξ with the original order. -/
theorem image_type {r : D → D → Prop} {z : D → Prop} {I : V.Domain}
    (tr : V.TransitiveSet I) (e : Elem V I → D) (inj : Function.Injective e)
    (pres : ∀ i j, r (e i) (e j) ↔ V.mem i.val j.val)
    (image : ∀ x, z x ↔ ∃ i, e i = x) :
    HasType V r z I := by
  have pre (i : Subtype z) : ∃ j, e j = i.val := (image _).mp i.property
  let π (i : Subtype z) : Elem V I := Classical.choose (pre i)
  have right (i : Subtype z) : e (π i) = i.val := Classical.choose_spec (pre i)
  let σ (j : Elem V I) : Subtype z := ⟨e j, (image _).mpr ⟨j, rfl⟩⟩
  have left (j : Elem V I) : π (σ j) = j := inj (right (σ j))
  refine ⟨fun i => (π i).val, ?_, ?_⟩
  · intro y
    constructor
    · intro hy
      exact ⟨σ ⟨y, hy⟩, congrArg Subtype.val (left ⟨y, hy⟩)⟩
    · rintro ⟨i, rfl⟩
      exact (π i).property
  · intro i y
    constructor
    · intro hy
      let j : Elem V I := ⟨y, tr _ (π i).property y hy⟩
      refine ⟨σ j, ?_, congrArg Subtype.val (left j)⟩
      have h := (pres j (π i)).mpr hy
      rw [right i] at h
      exact h
    · rintro ⟨j, h, rfl⟩
      apply (pres (π j) (π i)).mp
      rw [right j, right i]
      exact h

/-- The fallback is fixed independently of the element being encoded.
The input z is already a subset of the ordinal support. -/
noncomputable def decode (r : D → D → Prop) {η : V.Domain}
    (f : Elem V η → Elem V A) (fallback : Elem V A) (z : D → Prop) : Elem V A := by
  classical
  exact if h : ∃ i : Elem V η, HasType V r z i.val then f (Classical.choose h) else fallback

theorem decode_eq (wf : WellFounded V.mem) (ext : Extensional V)
    {r : D → D → Prop} {η : V.Domain}
    (f : Elem V η → Elem V A) (fallback : Elem V A) {z : D → Prop} {i : Elem V η}
    (hi : HasType V r z i.val) : decode r f fallback z = f i := by
  classical
  have h : ∃ j : Elem V η, HasType V r z j.val := ⟨i, hi⟩
  unfold decode
  rw [dite_eq_left h]
  exact congrArg f (Subtype.ext (unique wf ext (Classical.choose_spec h) hi))

/-- From an actual enumerator in the model, one admissible code per
index. The support of the chosen domain is the image ordinal σ(ξ), not
the set σ“ξ of its image points. -/
structure Code (Q : Charts T X V A) (r : D → D → Prop)
    {η : V.Domain} (f : Elem V η → Elem V A) (i : Elem V η) where
  transitive : V.TransitiveSet i.val
  dom : C
  powerset : ∀ z : D → Prop, (∀ x, z x → T.support dom x) → T.accepts dom z
  embed : Elem V i.val → D
  injective : Function.Injective embed
  compare : ∀ s t, r (embed s) (embed t) ↔ V.mem s.val t.val
  traceImage : ∀ x, T.seed X dom x ↔ ∃ j, embed j = x
  fallback : Elem V A
  admissible : Q.term dom (fun z => decode r f fallback z.val)

namespace Code

variable {Q : Charts T X V A} {r : D → D → Prop} {η : V.Domain}
  {f : Elem V η → Elem V A} {i : Elem V η} (c : Code Q r f i)

theorem captured : T.good X c.dom :=
  c.powerset _ (fun _ hx => hx.2)

noncomputable def representative : Q.Rep :=
  ⟨c.dom, c.captured, fun z => decode r f c.fallback z.val, c.admissible⟩

theorem recovers (wf : WellFounded V.mem) (ext : Extensional V) :
    Q.factor (Q.cls c.representative) = f i := by
  exact decode_eq wf ext f c.fallback
    (image_type c.transitive c.embed c.injective c.compare c.traceImage)

end Code

/-- `small` means a model-internal small subset of σ(M). A range-covering
family and its admitted ordinal decoders suffice without a global enumerator. -/
theorem onto (Q : Charts T X V A) (wf : WellFounded V.mem) (ext : Extensional V)
    (r : D → D → Prop) (small : (Elem V A → Prop) → Prop)
    (cover : ∀ x : Elem V A, ∃ y, small y ∧ y x)
    (enum : ∀ y, small y → ∃ (η : V.Domain) (f : Elem V η → Elem V A),
      (∀ x, y x → ∃ i, f i = x) ∧ (∀ i, Nonempty (Code Q r f i))) :
    Function.Surjective Q.factor := by
  intro x
  obtain ⟨y, hy, hx⟩ := cover x
  obtain ⟨η, f, lists, codes⟩ := enum y hy
  obtain ⟨i, hi⟩ := lists x hx
  obtain ⟨c⟩ := codes i
  exact ⟨Q.cls c.representative, (c.recovers wf ext).trans hi⟩

end UltimateL.FullCoding

