import UltimateL_Factor
import UltimateL_StationaryChain

/-!
# Poveda, Subclaim 2.17.2.1 and the countable decoder

The ground calculation of density is deliberately separate from the
post-generic calculation of surjectivity. In particular, the latter does
not assume that a ground measure remains complete in an extension.
The existence of the measurable cardinal, stationary partition, and
suitable hulls is not derived here.
-/

set_option autoImplicit false
namespace UltimateL.CountableCoding
open UltimateL.Capture UltimateL.Covering UltimateL.StationaryChain
  UltimateL.Factor YesMetaZFC.SetTheory

universe u v w
variable {D : Type v} {V : Structure.{w}} {δ : Region D} {rank : D → Region D}

/-- Data for one candidate tuple of the ground dense set. The enumeration
need not land entirely inside the target σ(M). -/
structure Program (D : Type v) (V : Structure.{w}) where
  O : Type v
  I : Type w
  R : Axis O
  ord : O → D
  params : Region D
  g : I → V.Domain
  S : I → Region O
  disjoint : ∀ i j s, S i s → S j s → i = j

namespace Program
variable (p : Program D V)

def support : Region D := fun x => ∃ i, p.ord i = x

def part (Z : Region D) : Region p.O := fun i => Z (p.ord i)

def fits (δ : Region D) (rank : D → Region D) (Z : Region D) : Prop :=
  sub p.params Z ∧ sub p.support (low δ rank Z)

def hit (Z : Region D) (i : p.I) : Prop :=
  ∃ s, p.R.IsSup (p.part Z) s ∧ p.S i s

/-- A label whose value actually belongs to σ(M) is eligible. -/
def eligible (A : V.Domain) (z : Region D) (i : p.I) : Prop :=
  p.hit z i ∧ V.mem (p.g i) A

theorem unique {z : Region D} {i j : p.I} (h : p.hit z i) (k : p.hit z j) : i = j := by
  obtain ⟨s, hs, hi⟩ := h
  obtain ⟨t, ht, hj⟩ := k
  exact p.disjoint i j s hi (p.R.sup_unique ht hs ▸ hj)

/-- This decoder uses only the tuple, target and fallback, never a
distinguished preselected index or the element x being represented. -/
noncomputable def decode {A : V.Domain} (fallback : Elem V A) (z : Region D) : Elem V A := by
  classical
  exact if h : ∃ i, p.eligible A z i then
    ⟨p.g (Classical.choose h), (Classical.choose_spec h).2⟩ else fallback

theorem decode_hit {A : V.Domain} (fallback : Elem V A) {z : Region D} {i : p.I}
    (h : p.hit z i) (hi : V.mem (p.g i) A) : (p.decode fallback z).val = p.g i := by
  have e : ∃ j, p.eligible A z j := ⟨i, h, hi⟩
  unfold decode
  rw [dite_eq_left e]
  exact congrArg p.g (p.unique (Classical.choose_spec e).1 h)

end Program

/-- Ground dense subset E_x. The predicate 'available' fixes which
tuples really belong to the ground universe. -/
def E (δ : Region D) (rank : D → Region D) (available : Program D V → Prop)
    (x : V.Domain) : Family D :=
  fun Z => ∃ p, available p ∧ p.fits δ rank Z ∧ ∃ i, p.g i = x ∧ p.hit Z i

/-- Local supply of the objects in the first paragraph of p. 12.
A countable hull over B and a sequence inside an elementary model
stays inside that model. This is used only for small generated hulls;
the intermediate μ-chain need not consist of forcing conditions. -/
structure Preparation (δ : Region D) (rank : D → Region D) (P : Family D)
    (Y : Region D) (p : Program D V) where
  B : Region D
  ext : endExt δ rank B Y
  fits : p.fits δ rank B
  iteration : Iteration p.R p.ord (low δ rank Y) B
  stationary : ∀ i, p.R.MeetsClubs (p.S i)
  cofinality : ∀ i s, p.S i s → p.R.CofOmega s
  hull : ∀ M, iteration.model M → sub B M →
    ∀ a : Nat → p.O, (∀ n, M (p.ord (a n))) →
      ∃ Z, P Z ∧ sub B Z ∧ sub Z M ∧ ∀ n, Z (p.ord (a n))

/-- Main combinatorial part of the density subclaim: the final Z is below
Y, not necessarily below B. The low-window calculation is at Y. -/
theorem extend {P : Family D} {Y : Region D} {p : Program D V}
    (s : Preparation δ rank P Y p) (i : p.I) :
    ∃ Z, P Z ∧ endExt δ rank Z Y ∧ p.fits δ rank Z ∧ p.hit Z i := by
  obtain ⟨j, hj, a, ha, thinning⟩ := s.iteration.hit (s.stationary i) (s.cofinality i)
  obtain ⟨Z, hz, bz, zm, az⟩ := s.hull _ (s.iteration.stage_model j)
    (s.iteration.base_sub j) a ha
  refine ⟨Z, hz, ⟨s.ext.1.trans bz, ?_⟩,
    ⟨s.fits.1.trans bz, s.fits.2.trans (low_mono bz)⟩, _, thinning Z az zm, hj⟩
  intro x hl hx
  exact s.ext.2 x hl (s.iteration.protected_window j x hl (zm x hx))

/-- Use the actual measure-based covering lemma before choosing the
measurable and the partition. `prepare` need only apply to conditions
that already have a covering set for x. -/
theorem dense_of_cover (P : Presentation D) (available : Program D V → Prop)
    (x : V.Domain) (x₀ : D) (ambient : P.ambient x₀)
    (prepare : ∀ Y, P.conditions Y → P.covers x₀ Y →
      ∃ p, available p ∧ (∃ i, p.g i = x) ∧
        Nonempty (Preparation P.δ P.V P.conditions Y p)) :
    dense P.δ P.V P.conditions (E P.δ P.V available x) := by
  intro X hx
  obtain ⟨Y, hy, yx, cover⟩ := P.cover_dense ambient X hx
  obtain ⟨p, hp, ⟨i, hi⟩, ⟨s⟩⟩ := prepare Y hy cover
  obtain ⟨Z, hz, zy, fits, hit⟩ := extend s i
  exact ⟨Z, hz, zy.trans yx, p, hp, fits, i, hi, hit⟩

/-- An explicit notion of at most countably many points. -/
def Counted (S : Region D) : Prop :=
  ∃ e : D → Nat, ∀ x y, S x → S y → e x = e y → x = y

theorem Counted.mono {S Z : Region D} (h : Counted Z) (subZ : sub S Z) : Counted S := by
  obtain ⟨e, hinj⟩ := h
  exact ⟨e, fun x y hx hy => hinj x y (subZ _ hx) (subZ _ hy)⟩

variable {C : Type u} {T : LocalGeneric.Tower C D} {X : Region D} {A : V.Domain}

/-- Post-generic realization of the collapse π([μ]^ω) and of the graph
of the decoder. It is enough that *represented*, countable subfamilies
of the support are accepted; arbitrary external subsets are not required. -/
structure Realization (Q : Charts T X V A) (p : Program D V) (Z : Region D) where
  dom : C
  support : T.support dom = p.support
  represented : Region D → Prop
  traceRepresented : represented (trace Z p.support)
  family : ∀ z, represented z → Counted z → sub z p.support → T.accepts dom z
  fallback : Elem V A
  admissible : Q.term dom (fun z => p.decode fallback z.val)

/-- The equality of traces on μ is derived from directedness of K and
the location of μ below the cutoff, rather than assumed for the seed. -/
theorem seed_eq {K : Family D} {Z W : Region D} {p : Program D V}
    (dir : directed δ rank K) (hz : K Z) (fits : p.fits δ rank Z)
    (hx : X = trace (unionOf K) W) (below : sub p.support W)
    {a : C} (hs : T.support a = p.support) : T.seed X a = trace Z p.support := by
  have ext := union_endExt dir hz
  change trace X (T.support a) = _
  rw [hs, hx]
  apply trace_eq
  intro x h
  exact ⟨fun h' => ext.2 x (fits.2 _ h) h'.1, fun h' => ⟨ext.1 _ h', below x h⟩⟩

theorem preimage (Q : Charts T X V A) {p : Program D V} {Z : Region D}
    (real : Realization Q p Z) (hZ : Counted Z)
    (eq : T.seed X real.dom = trace Z p.support)
    {x : Elem V A} {i : p.I} (hi : p.g i = x.val) (hit : p.hit Z i) :
    ∃ q, Q.factor q = x := by
  have good : T.good X real.dom := by
    change T.accepts real.dom (T.seed X real.dom)
    rw [eq]
    exact real.family _ real.traceRepresented (hZ.mono (fun _ h => h.1)) (fun _ h => h.2)
  let f : Q.Rep := ⟨real.dom, good, fun z => p.decode real.fallback z.val, real.admissible⟩
  refine ⟨Q.cls f, Subtype.ext ?_⟩
  change (p.decode real.fallback (T.seed X real.dom)).val = x.val
  have he : p.part (T.seed X real.dom) = p.part Z := by
    rw [eq]
    funext j
    exact propext ⟨And.left, fun h => ⟨h, j, rfl⟩⟩
  have hs : p.hit (T.seed X real.dom) i := by
    unfold Program.hit
    rw [he]
    exact hit
  exact (p.decode_hit real.fallback hs (hi.symm ▸ x.property)).trans hi

/-- Countable branch of the factor surjectivity argument. The density
argument above and this generic argument are separated by `denseE`. -/
theorem onto (Q : Charts T X V A) {ground : Family D → Prop} {P K : Family D}
    (g : generic δ rank ground P K) {W : Region D} (hx : X = trace (unionOf K) W)
    (countable : ∀ Z, P Z → Counted Z)
    (available : Program D V → Prop)
    (groundE : ∀ x : Elem V A, ground (E δ rank available x.val))
    (denseE : ∀ x : Elem V A, dense δ rank P (E δ rank available x.val))
    (window : ∀ p, available p → sub p.support W)
    (realize : ∀ p Z, available p → K Z → p.fits δ rank Z → Nonempty (Realization Q p Z)) :
    Function.Surjective Q.factor := by
  intro x
  obtain ⟨Z, hz, p, hp, fits, i, hi, hit⟩ := g.2.2 _ (groundE x) (denseE x)
  obtain ⟨r⟩ := realize p Z hp hz fits
  exact preimage Q r (countable Z (g.1 Z hz))
    (seed_eq g.2.1 hz fits hx (window _ hp) r.support) hi hit

end UltimateL.CountableCoding

