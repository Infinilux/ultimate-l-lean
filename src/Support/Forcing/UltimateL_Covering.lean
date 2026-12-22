import UltimateL_Capture

/-!
# Covering and cofinality (Poveda, 2.12–2.14)

We give a direct proof of the measure-one end-extension step. For each
Skolem term with old parameters, at most one output can have a large
fiber. If there is such an output, elementarity puts it in the old model.
Intersect the complements of the bad fibers, first over each small Vβ,
then over β in the model, then over the term codes. This route needs
completeness and fineness, not normality or a formed ultrapower.

The measure and definable Skolem presentation are *inputs* in the ground
universe. The final statements about a generic union need only the density
and the specified ground sets, not external completeness in a forcing
extension. `Capture.endExt` uses the actual union of the rank windows.
-/

set_option autoImplicit false

namespace UltimateL.Covering
open UltimateL.Capture

universe u
variable {D : Type u}

/-- `small` on index sets represents ground cardinality below δ.
`large` is evaluated on predicates on the ambient domain, concentrated
on the eligible approximations. -/
structure Measure (D : Type u) where
  small : Region D → Prop
  large : Region D → Prop
  witness : ∀ {A}, large A → ∃ y, A y
  monotone : ∀ {A B}, sub A B → large A → large B
  inter : ∀ {A B}, large A → large B → large (trace A B)
  complement : ∀ {A}, ¬ large A → large (fun y => ¬ A y)
  complete : ∀ {I}, small I → ∀ F : D → Region D,
    (∀ i, I i → large (F i)) → large (fun y => ∀ i, I i → F i y)

namespace Measure

variable (U : Measure D)

theorem fiber_unique {f : D → D} {x z : D}
    (hx : U.large (fun y => f y = x)) (hz : U.large (fun y => f y = z)) :
    x = z := by
  obtain ⟨y, hy, hz'⟩ := U.witness (U.inter hx hz)
  exact hy.symm.trans hz'

/-- This predicate is the part of Tarski–Vaught needed here. Its
application to a large fiber is a standard definability obligation,
not a premise asserting that hulls end-extend. -/
def ElementaryFor (X : Region D) (admissible : Region D → Prop) : Prop :=
  ∀ φ, admissible φ → (∃ x, φ x) → ∃ x, X x ∧ φ x

theorem large_value_mem {f : D → D} {x : D} {X : Region D} {A : Region D → Prop}
    (elem : ElementaryFor X A)
    (definable : A (fun z => U.large (fun y => f y = z)))
    (hx : U.large (fun y => f y = x)) : X x := by
  obtain ⟨z, hz, hz'⟩ := elem _ definable ⟨x, hx⟩
  exact U.fiber_unique hz' hx ▸ hz

/-- Simultaneously avoid every fiber over a point of the rank window
that is not already in the old model. -/
theorem avoid_window {f : D → D} {X R : Region D} {A : Region D → Prop}
    (elem : ElementaryFor X A)
    (definable : A (fun z => U.large (fun y => f y = z)))
    (rsmall : U.small R) :
    U.large (fun y => R (f y) → X (f y)) := by
  have h := U.complete rsmall (fun x y => f y = x → X x) (by
    intro x _
    by_cases hx : U.large (fun y => f y = x)
    · exact U.monotone (fun _ _ _ => U.large_value_mem elem definable hx) hx
    · exact U.monotone (fun _ hn he => (hn he).elim) (U.complement hx))
  exact U.monotone (fun y hy hR => hy (f y) hR rfl) h

end Measure

/-- A term code indexes the *function* s ↦ t(x⃗,s), including its fixed
tuple of old parameters. The candidate hull is defined by evaluation;
the interface does not supply a no-new-low or covering property. -/
structure Presentation (D : Type u) where
  μ : Measure D
  δ : Region D
  V : D → Region D
  ambient : Region D
  mem : D → D → Prop
  approx : Region D
  conditions : Family D
  formulas : Region D → Family D
  terms : Region D → Region D
  eval : D → D → D
  fine : ∀ x, ambient x → μ.large (fun y => approx y ∧ mem x y)
  windowSmall : ∀ β, δ β → μ.small (V β)
  modelSmall : ∀ X, conditions X → μ.small X
  termsSmall : ∀ X, conditions X → μ.small (terms X)
  elementary : ∀ X, conditions X → Measure.ElementaryFor X (formulas X)
  fiberFormula : ∀ X, conditions X → ∀ t, terms X t →
    formulas X (fun z => μ.large (fun s => eval t s = z))
  parameters : ∀ X, conditions X → ∀ x, X x → ∃ t, terms X t ∧ ∀ y, eval t y = x
  variableTerm : ∀ X, conditions X → ∃ t, terms X t ∧ ∀ y, eval t y = y
  hullCondition : ∀ X, conditions X → ∀ y, approx y →
    conditions (fun z => ∃ t, terms X t ∧ eval t y = z)

namespace Presentation
variable (A : Presentation D)

def hull (X : Region D) (y : D) : Region D := fun z => ∃ t, A.terms X t ∧ A.eval t y = z

theorem hull_extends {X : Region D} (hX : A.conditions X) (y : D) : sub X (A.hull X y) := by
  intro z hz
  obtain ⟨t, ht, h⟩ := A.parameters X hX z hz
  exact ⟨t, ht, h y⟩

theorem hull_mem {X : Region D} (hX : A.conditions X) (y : D) : A.hull X y y := by
  obtain ⟨t, ht, h⟩ := A.variableTerm X hX
  exact ⟨t, ht, h y⟩

/-- Measure-one step of Lemma 2.12. Completeness is applied to the
old model, to each old window and to the term family separately. -/
theorem large_endExt {X : Region D} (hX : A.conditions X) :
    A.μ.large (fun y => endExt A.δ A.V (A.hull X y) X) := by
  have perTerm (t : D) (ht : A.terms X t) :
      A.μ.large (fun y => low A.δ A.V X (A.eval t y) → X (A.eval t y)) := by
    have together := A.μ.complete (A.modelSmall X hX)
      (fun β y => A.δ β → A.V β (A.eval t y) → X (A.eval t y)) (by
        intro β _
        by_cases hb : A.δ β
        · exact A.μ.monotone (fun _ h _ => h) (A.μ.avoid_window
            (A.elementary X hX) (A.fiberFormula X hX t ht) (A.windowSmall β hb))
        · have all : A.μ.large (fun _ => True) := by
            have empty : ¬ A.μ.large (fun _ => False) := by
              intro e
              obtain ⟨_, he⟩ := A.μ.witness e
              exact he
            exact A.μ.monotone (fun _ _ => True.intro) (A.μ.complement empty)
          exact A.μ.monotone (fun _ _ d => (hb d).elim) all)
    refine A.μ.monotone ?_ together
    rintro y hy ⟨β, hβ, hd, hv⟩
    exact hy β hβ hd hv
  have together := A.μ.complete (A.termsSmall X hX)
    (fun t y => low A.δ A.V X (A.eval t y) → X (A.eval t y)) perTerm
  refine A.μ.monotone ?_ together
  intro y hy
  refine ⟨A.hull_extends hX y, ?_⟩
  rintro z hl ⟨t, ht, rfl⟩
  exact hy t ht hl

/-- Dₓ: the new model contains a *set y containing x*. It need not contain
x itself. -/
def covers (x : D) (X : Region D) : Prop := ∃ y, X y ∧ A.approx y ∧ A.mem x y

theorem cover_open {x : D} {Y X : Region D} (ext : endExt A.δ A.V Y X)
    (hx : A.covers x X) : A.covers x Y := by
  obtain ⟨y, hy, h⟩ := hx
  exact ⟨y, ext.1 y hy, h⟩

theorem cover_dense {x : D} (hx : A.ambient x) :
    dense A.δ A.V A.conditions (A.covers x) := by
  intro X hX
  obtain ⟨y, hExt, hy, hxy⟩ := A.μ.witness (A.μ.inter (A.large_endExt hX) (A.fine x hx))
  exact ⟨A.hull X y, A.hullCondition X hX y hy, hExt, y, A.hull_mem hX y, hy, hxy⟩

end Presentation

/-- Only a ground-model density statement is needed at this stage. -/
theorem union_cover {δ : Region D} {V : D → Region D}
    {ground : Family D → Prop} {P K : Family D}
    (g : generic δ V ground P K) (ap : Region D) (mem : D → D → Prop)
    {x : D} (hg : ground (fun X => ∃ y, X y ∧ ap y ∧ mem x y))
    (hd : dense δ V P (fun X => ∃ y, X y ∧ ap y ∧ mem x y)) :
    ∃ y, unionOf K y ∧ ap y ∧ mem x y := by
  obtain ⟨X, hX, y, hy, h⟩ := g.2.2 _ hg hd
  exact ⟨y, ⟨X, hX, hy⟩, h⟩

/-- Corollary 2.13. Apply covering to a *strict successor* below δ;
the supremum itself may equal the largest covered ordinal. -/
theorem cofinal_trace {X δ B ap : Region D} {mem : D → D → Prop}
    (subδ : sub δ B)
    (lim : ∀ α, δ α → ∃ β, δ β ∧ mem α β)
    (cover : ∀ β, δ β → ∃ y, X y ∧ ap y ∧ mem β y)
    (supremum : ∀ y, X y → ap y → ∃ s, X s ∧ δ s ∧
      ∀ β, δ β → mem β y → ∀ α, mem α β → mem α s) :
    ∀ α, δ α → ∃ s, trace X B s ∧ δ s ∧ mem α s := by
  intro α ha
  obtain ⟨β, hb, hab⟩ := lim α ha
  obtain ⟨y, hxy, hy, hby⟩ := cover β hb
  obtain ⟨s, hs, hd, upper⟩ := supremum y hxy hy
  exact ⟨s, ⟨hs, subδ s hd⟩, hd, upper β hb hby α hab⟩

/-- Lemma 2.14, localization step: the generic union agrees below α with
a single condition. In the countable case every such segment is countable. -/
theorem localize_segment {δ : Region D} {V : D → Region D} {K : Family D}
    {mem : D → D → Prop}
    (hK : directed δ V K)
    (cofinal : ∀ α, δ α → ∃ β, unionOf K β ∧ δ β ∧ mem α β)
    (ranks : ∀ α β x, δ β → mem α β → mem x α → V β x)
    {α : D} (ha : δ α) :
    ∃ Y, K Y ∧ trace (unionOf K) (fun x => mem x α) = trace Y (fun x => mem x α) := by
  obtain ⟨β, ⟨Y, hY, hb⟩, hd, hab⟩ := cofinal α ha
  have ext := union_endExt hK hY
  refine ⟨Y, hY, trace_eq ?_⟩
  intro x hx
  exact ⟨ext.2 x ⟨β, hb, hd, ranks α β x hd hab hx⟩, ext.1 x⟩

end UltimateL.Covering
