import UltimateL_LocalGeneric
import YesMetaZFC.Model.SetTheory.OrderSemantics
import YesMetaZFC.SetTheory.WellFounded.Basic

/-!
# Generic factor map, Lemma 2.17 (pp. 10–13)

We use the image presentation of the local tower from `LocalGeneric`.
The image σ(f) of a representative need not be constant; its domain is σ(a).
Importantly, we allow only *internal* functions, not all functions into σ(M).

The two atomic relations are **defined by common refinement**, not by their
desired values at the seed. Their reflection follows by cutting an internal
test out of a condition. The hypothesis `cut` is the stationarity/elementarity
obligation: an internal positive piece is represented by a condition.
This module does not construct that realization from supercompactness.
-/

set_option autoImplicit false
namespace UltimateL.Factor
open UltimateL.LocalGeneric YesMetaZFC.SetTheory
universe u v w

/-- We work in an ambient membership structure, allowing σ(M) to be empty. -/
abbrev Elem (V : Structure.{w}) (A : V.Domain) := { x : V.Domain // V.mem x A }

def predMem {V : Structure.{w}} {A : V.Domain} (x y : Elem V A) : Prop :=
  V.mem x.val y.val

/-- Closure under an operation given by its graph. -/
def Closed {D : Type v} (z : D → Prop) (F : List D → D → Prop) : Prop :=
  ∀ l y, (∀ x, x ∈ l → z x) → F l y → z y

variable {C : Type u} {D : Type v} {V : Structure.{w}} {A : V.Domain}
  {T : Tower C D} {X : D → Prop}

/--
`term` describes the images of functions in the collapsed model. `test`
describes internal predicates on a domain. `clubOp` ranges over internal
closure operations on its support. In the intended application `cut` uses
elementarity: a nonstationary *internal* piece would have an internal
avoiding club, while a stationary piece gives the required label d.
-/
structure Charts (T : Tower C D) (X : D → Prop) (V : Structure.{w}) (A : V.Domain) where
  filter : T.IsFilter X
  term : ∀ a, (T.Index a → Elem V A) → Prop
  test : ∀ a, (T.Index a → Prop) → Prop
  clubOp : C → (List D → D → Prop) → Prop
  onSupport : ∀ {a F}, clubOp a F → Closed (T.support a) F
  onModel : ∀ {a F}, clubOp a F → Closed X F
  pull : ∀ {a b f} (h : T.le b a), term a f → term b (fun i => f (T.project h i))
  eqTest : ∀ {a f g}, term a f → term a g → test a (fun z => f z = g z)
  memTest : ∀ {a f g}, term a f → term a g → test a (fun z => predMem (f z) (g z))
  cut : ∀ {a P}, test a P →
    (∀ F, clubOp a F → ∃ z : T.Index a, Closed z.val F ∧ P z) →
    ∃ d, T.support d = T.support a ∧
      ∀ z, T.accepts d z ↔ ∃ hz : T.accepts a z, P ⟨z, hz⟩

namespace Charts

variable (Q : Charts T X V A)

/-- The point X ∩ supp(a) is closed under each internal club operation. -/
theorem seedClosed {a : C} {F : List D → D → Prop} (hf : Q.clubOp a F) :
    Closed (T.seed X a) F := by
  intro l y hl fy
  exact ⟨Q.onModel hf l y (fun x hx => (hl x hx).1) fy,
    Q.onSupport hf l y (fun x hx => (hl x hx).2) fy⟩

/-- Uniformize a true internal predicate on a stronger captured condition. -/
theorem refineTest {a : C} {P : T.Index a → Prop} (hp : Q.test a P)
    (ha : T.good X a) (h : P (T.point ha)) :
    ∃ d, T.good X d ∧ ∃ hda : T.le d a, ∀ z, P (T.project hda z) := by
  obtain ⟨d, hs, piece⟩ := Q.cut hp (fun _ hf => ⟨T.point ha, Q.seedClosed hf, h⟩)
  have hd : T.good X d := by
    change T.accepts d (trace X (T.support d))
    rw [hs]
    exact (piece _).mpr ⟨ha, h⟩
  have hda : T.le d a := by
    apply T.le_iff.mpr
    refine ⟨fun _ hx => hs.symm ▸ hx, ?_⟩
    intro z hz
    obtain ⟨hz', _⟩ := (piece z).mp hz
    change T.accepts a (T.restrict a z)
    rw [T.restrict_eq hz']
    exact hz'
  refine ⟨d, hd, hda, ?_⟩
  intro z
  obtain ⟨hz, hit⟩ := (piece _).mp z.property
  have e : T.project hda z = ⟨z.val, hz⟩ := Subtype.ext (T.restrict_eq hz)
  exact e.symm ▸ hit

structure Rep where
  dom : C
  good : T.good X dom
  fn : T.Index dom → Elem V A
  internal : Q.term dom fn

def value (f : Q.Rep) : Elem V A := f.fn (T.point f.good)

/-- The usual tower relation: on some common good refinement all points
satisfy the indicated relation. -/
def Below (R : Elem V A → Elem V A → Prop) (f g : Q.Rep) : Prop :=
  ∃ c, T.good X c ∧ ∃ (hf : T.le c f.dom) (hg : T.le c g.dom),
    ∀ z, R (f.fn (T.project hf z)) (g.fn (T.project hg z))

theorem below_iff {R : Elem V A → Elem V A → Prop}
    (internal : ∀ {a f g}, Q.term a f → Q.term a g → Q.test a (fun z => R (f z) (g z)))
    (f g : Q.Rep) : Q.Below R f g ↔ R (Q.value f) (Q.value g) := by
  constructor
  · rintro ⟨c, hc, hf, hg, all⟩
    have hz := all (T.point hc)
    rw [T.project_point hf hc f.good, T.project_point hg hc g.good] at hz
    exact hz
  · intro h
    obtain ⟨c, hc, hf, hg⟩ := Q.filter.directed f.good g.good
    have hp := internal (Q.pull hf f.internal) (Q.pull hg g.internal)
    have hit : R (f.fn (T.project hf (T.point hc))) (g.fn (T.project hg (T.point hc))) := by
      rw [T.project_point hf hc f.good, T.project_point hg hc g.good]
      exact h
    obtain ⟨d, hd, hdc, test⟩ := Q.refineTest hp hc hit
    refine ⟨d, hd, T.le_trans hdc hf, T.le_trans hdc hg, ?_⟩
    intro z
    rw [← T.project_comp hdc hf z, ← T.project_comp hdc hg z]
    exact test z

theorem eq_iff (f g : Q.Rep) : Q.Below Eq f g ↔ Q.value f = Q.value g :=
  Q.below_iff Q.eqTest f g

theorem mem_iff (f g : Q.Rep) : Q.Below predMem f g ↔ predMem (Q.value f) (Q.value g) :=
  Q.below_iff Q.memTest f g

def agreement : Setoid Q.Rep where
  r := Q.Below Eq
  iseqv := {
    refl := fun a => (Q.eq_iff a a).mpr rfl
    symm := fun {a b} h => (Q.eq_iff b a).mpr ((Q.eq_iff a b).mp h).symm
    trans := fun {a b c} h k => (Q.eq_iff a c).mpr
      (((Q.eq_iff a b).mp h).trans ((Q.eq_iff b c).mp k)) }

abbrev Ult := Quotient Q.agreement

def cls (f : Q.Rep) : Q.Ult := Quotient.mk Q.agreement f

def factor : Q.Ult → Elem V A :=
  Quotient.lift Q.value (fun f g h => (Q.eq_iff f g).mp h)

@[simp] theorem factor_cls (f : Q.Rep) : Q.factor (Q.cls f) = Q.value f := rfl

theorem factor_injective : Function.Injective Q.factor := by
  intro u v
  refine Quotient.inductionOn₂ u v ?_
  intro f g h
  exact Quotient.sound ((Q.eq_iff f g).mpr h)

/-- This relation is inherited directly from the common-refinement test. -/
def mem (x y : Q.Ult) : Prop :=
  Quotient.liftOn₂ x y (Q.Below predMem) (by
    intro f g f' g' hf hg
    apply propext
    rw [Q.mem_iff f g, Q.mem_iff f' g', (Q.eq_iff f f').mp hf, (Q.eq_iff g g').mp hg])

theorem factor_mem (x y : Q.Ult) :
    Q.mem x y ↔ V.mem (Q.factor x).val (Q.factor y).val := by
  refine Quotient.inductionOn₂ x y ?_
  exact Q.mem_iff

/-- External well-foundedness does not require surjectivity. -/
theorem wellFounded (wf : WellFounded V.mem) : WellFounded Q.mem :=
  Subrelation.wf (fun {x y} h => (Q.factor_mem x y).mp h)
    (InvImage.wf (fun u : Q.Ult => (Q.factor u).val) wf)

/-- Paper's minimal-element version of well-foundedness, using YesMetaZFC. -/
theorem minimal (wf : WellFounded V.mem) :
    YesMetaZFC.SetTheory.WellFounded.HasMinimalElements Q.mem :=
  YesMetaZFC.SetTheory.WellFounded.min_exists_of_wf_l (Q.wellFounded wf)

/-- A relation-preserving function onto a transitive set lists exactly its
predecessors. This is the Mostowski recursion equation. -/
def Collapse (π : Q.Ult → V.Domain) : Prop :=
  ∀ u y, V.mem y (π u) ↔ ∃ v, Q.mem v u ∧ π v = y

theorem factor_collapse (tr : V.TransitiveSet A) (onto : Function.Surjective Q.factor) :
    Q.Collapse (fun u => (Q.factor u).val) := by
  intro u y
  constructor
  · intro hy
    obtain ⟨v, e⟩ := onto ⟨y, tr _ (Q.factor u).property y hy⟩
    have hv : (Q.factor v).val = y := congrArg Subtype.val e
    exact ⟨v, (Q.factor_mem v u).mpr (hv.symm ▸ hy), hv⟩
  · rintro ⟨v, h, rfl⟩
    exact (Q.factor_mem v u).mp h

theorem extensional (ext : Extensional V) (tr : V.TransitiveSet A)
    (onto : Function.Surjective Q.factor)
    (u v : Q.Ult) (same : ∀ w, Q.mem w u ↔ Q.mem w v) : u = v := by
  apply Q.factor_injective
  apply Subtype.ext
  apply ext.eq_of_same_members
  intro y
  have h := Q.factor_collapse tr onto
  rw [h u y, h v y]
  exact ⟨fun ⟨w, hw, e⟩ => ⟨w, (same w).mp hw, e⟩,
    fun ⟨w, hw, e⟩ => ⟨w, (same w).mpr hw, e⟩⟩

/-- Uniqueness is proved by induction on the actual quotient relation.
The collapse map π is not assumed to agree with the factor map. -/
theorem collapse_eq (wf : WellFounded V.mem) (ext : Extensional V)
    {π ρ : Q.Ult → V.Domain} (p : Q.Collapse π) (q : Q.Collapse ρ) : π = ρ := by
  funext u
  refine (Q.wellFounded wf).induction (C := fun x => π x = ρ x) u ?_
  intro x ih
  apply ext.eq_of_same_members
  intro y
  rw [p x y, q x y]
  exact ⟨fun ⟨z, hz, e⟩ => ⟨z, hz, (ih z hz).symm.trans e⟩,
    fun ⟨z, hz, e⟩ => ⟨z, hz, (ih z hz).trans e⟩⟩

/-- Any Mostowski image B of this quotient is literally the target A. -/
theorem collapse_range (wf : WellFounded V.mem) (ext : Extensional V)
    (tr : V.TransitiveSet A) (onto : Function.Surjective Q.factor)
    {π : Q.Ult → V.Domain} (p : Q.Collapse π) {B : V.Domain}
    (range : ∀ y, V.mem y B ↔ ∃ u, π u = y) : B = A := by
  have e := Q.collapse_eq wf ext p (Q.factor_collapse tr onto)
  apply ext.eq_of_same_members
  intro y
  rw [range y, e]
  constructor
  · rintro ⟨u, rfl⟩
    exact (Q.factor u).property
  · intro hy
    obtain ⟨u, hu⟩ := onto ⟨y, hy⟩
    exact ⟨u, congrArg Subtype.val hu⟩

/-- For a representative of the form σ(f), evaluation after collapse gives
σ(f)(X ∩ supp(σ(dom f))). In particular this applies to constants. -/
theorem collapse_cls (wf : WellFounded V.mem) (ext : Extensional V)
    (tr : V.TransitiveSet A) (onto : Function.Surjective Q.factor)
    {π : Q.Ult → V.Domain} (p : Q.Collapse π) (f : Q.Rep) :
    π (Q.cls f) = (f.fn (T.point f.good)).val := by
  rw [Q.collapse_eq wf ext p (Q.factor_collapse tr onto)]
  rfl

end Charts
end UltimateL.Factor
