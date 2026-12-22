import UltimateL_Covering

/-!
# The continuous-chain argument in Poveda's Subclaim 2.17.2.1 (p. 12)

We construct a chain by well-founded recursion, rather than assuming a
seed that already hits the selected stationary set. At every step, μ-
completeness and the old model's definability of large fibers allow a new
generator above the previous bound without adding elements to the old
low window. `Iteration` records the *input* Skolem and measure properties;
their construction in the ground universe is not asserted here.
-/

set_option autoImplicit false
namespace UltimateL.StationaryChain
open UltimateL.Capture UltimateL.Covering

universe v w

/-- The strict order of the ordinals below the chosen μ. -/
structure Axis (O : Type w) where
  lt : O → O → Prop
  wf : WellFounded lt
  trans : ∀ {i j k}, lt i j → lt j k → lt i k
  total : ∀ i j, i = j ∨ lt i j ∨ lt j i

namespace Axis
variable {O : Type w} (R : Axis O)

def le (i j : O) : Prop := i = j ∨ R.lt i j

theorem lt_le {i j k : O} (h : R.lt i j) (k' : R.le j k) : R.lt i k := by
  rcases k' with rfl | h'
  · exact h
  · exact R.trans h h'

theorem le_trans {i j k : O} (h : R.le i j) (k' : R.le j k) : R.le i k := by
  rcases h with rfl | h'
  · exact k'
  · exact Or.inr (R.lt_le h' k')

theorem not_le {i j : O} (h : R.lt i j) : ¬ R.le j i := by
  intro k
  have hii := R.lt_le h k
  exact R.wf.induction (C := fun x => ¬ R.lt x x) i (fun x ih hxx => ih x hxx hxx) hii

theorem le_antisymm {i j : O} (h : R.le i j) (k : R.le j i) : i = j :=
  h.resolve_right (fun h' => R.not_le h' k)

def IsSup (S : Region O) (s : O) : Prop :=
  (∀ i, S i → R.le i s) ∧ (∀ b, (∀ i, S i → R.le i b) → R.le s b)

theorem sup_unique {S : Region O} {s t : O} (hs : R.IsSup S s) (ht : R.IsSup S t) :
    s = t :=
  R.le_antisymm (hs.2 t ht.1) (ht.2 s hs.1)

def Limit (i : O) : Prop :=
  (∃ j, R.lt j i) ∧ ∀ j, R.lt j i → ∃ k, R.lt j k ∧ R.lt k i

/-- The precise stationary-set consequence used: meeting the range of
every strictly increasing continuous sequence of length μ. -/
def MeetsClubs (S : Region O) : Prop :=
  ∀ c : O → O, (∀ i j, R.lt i j → R.lt (c i) (c j)) →
    (∀ i, R.Limit i → ∀ b, (∀ j, R.lt j i → R.le (c j) b) → R.le (c i) b) →
    ∃ i, S (c i)

def CofOmega (s : O) : Prop :=
  ∃ a : Nat → O, (∀ n, R.lt (a n) s) ∧
    ∀ b, (∀ n, R.le (a n) b) → R.le s b

/-- A countable sequence cofinal in the supremum can be replaced by a
countable sequence *inside S* with the same supremum. -/
theorem thin {S : Region O} {s : O} (hs : R.IsSup S s) (hω : R.CofOmega s) :
    ∃ a : Nat → O, (∀ n, S (a n)) ∧
      ∀ Z : Region O, (∀ n, Z (a n)) → sub Z S → R.IsSup Z s := by
  obtain ⟨b, lt, cofinal⟩ := hω
  have choose (n : Nat) : ∃ i, S i ∧ R.lt (b n) i := by
    apply Classical.byContradiction
    intro h
    apply R.not_le (lt n)
    apply hs.2
    intro i hi
    rcases R.total i (b n) with e | hij | hji
    · exact Or.inl e
    · exact Or.inr hij
    · exact False.elim (h ⟨i, hi, hji⟩)
  let a (n : Nat) := Classical.choose (choose n)
  have both (n : Nat) : S (a n) ∧ R.lt (b n) (a n) := Classical.choose_spec (choose n)
  refine ⟨a, fun n => (both n).1, ?_⟩
  intro Z ha subZ
  exact ⟨fun i hi => hs.1 i (subZ i hi),
    fun d upper => cofinal d (fun n => Or.inr (R.lt_le (both n).2 (upper _ (ha n))))⟩

end Axis

variable {O : Type w} {D : Type v} {R : Axis O} {ord : O → D}
  {L B : Region D}

/-- Inputs to the chain construction. `model` is the class of small
elementary hulls, not the class of countable side conditions. The model
closure assumption is for increasing unions of length less than μ.
`B` is the intermediate Y'; `L` is the window belonging to Y, not Y'. -/
structure Iteration (R : Axis O) (ord : O → D) (L B : Region D) where
  U : Measure D
  model : Family D
  term : Region D → Region D
  eval : D → D → D
  formulas : Region D → Family D
  bound : Region D → O
  base : model B
  lowSmall : U.small L
  termsSmall : ∀ M, model M → U.small (term M)
  elem : ∀ M, model M → Measure.ElementaryFor M (formulas M)
  definable : ∀ M, model M → ∀ t, term M t →
    formulas M (fun x => U.large (fun y => eval t y = x))
  constant : ∀ M, model M → ∀ x, M x → ∃ t, term M t ∧ ∀ y, eval t y = x
  projection : ∀ M, model M → ∃ t, term M t ∧ ∀ y, eval t y = y
  tail : ∀ i, U.large (fun y => ∃ j, R.lt i j ∧ ord j = y)
  hull : ∀ M, model M → ∀ i, model (fun x => ∃ t, term M t ∧ eval t (ord i) = x)
  bounded : ∀ M, model M → R.IsSup (fun i => M (ord i)) (bound M)
  unions : ∀ (i : O) (K : O → Region D), (∀ j, R.lt j i → model (K j)) →
    (∀ j, R.lt j i → sub B (K j)) →
    (∀ j k, R.lt j k → R.lt k i → sub (K j) (K k)) →
    model (fun x => B x ∨ ∃ j, R.lt j i ∧ K j x)

namespace Iteration
variable (F : Iteration R ord L B)

/-- One can always go strictly higher while preserving the protected
window. Completeness is used twice: over the values of a term and then
over all the term codes. -/
theorem progress {M : Region D} (hM : F.model M) :
    ∃ N, F.model N ∧ sub M N ∧ (∀ x, L x → N x → M x) ∧
      ∃ j, R.lt (F.bound M) j ∧ N (ord j) := by
  have all := F.U.complete (F.termsSmall M hM) (fun t y => L (F.eval t y) → M (F.eval t y))
    (fun t ht => F.U.avoid_window (F.elem M hM) (F.definable M hM t ht) F.lowSmall)
  obtain ⟨_, safe, i, hi, rfl⟩ := F.U.witness (F.U.inter all (F.tail (F.bound M)))
  refine ⟨_, F.hull M hM i, ?_, ?_, i, hi, ?_⟩
  · intro x hx
    obtain ⟨t, ht, he⟩ := F.constant M hM x hx
    exact ⟨t, ht, he _⟩
  · rintro x hl ⟨t, ht, rfl⟩
    exact safe t ht hl
  · obtain ⟨t, ht, he⟩ := F.projection M hM
    exact ⟨t, ht, he _⟩

noncomputable def next (M : Region D) : Region D := by
  classical
  exact if h : F.model M then Classical.choose (F.progress h) else M

theorem next_spec {M : Region D} (h : F.model M) :
    F.model (F.next M) ∧ sub M (F.next M) ∧ (∀ x, L x → F.next M x → M x) ∧
      ∃ j, R.lt (F.bound M) j ∧ F.next M (ord j) := by
  unfold next
  rw [dite_eq_left h]
  exact Classical.choose_spec (F.progress h)

/-- Mᵢ = Y' ∪ ⋃_{j<i} next(Mⱼ). In particular there is no assumption
of a supplied continuous chain. -/
noncomputable def stage : O → Region D :=
  R.wf.fix (C := fun _ => Region D)
    (fun i previous x => B x ∨ ∃ j, ∃ h : R.lt j i, F.next (previous j h) x)

theorem stage_eq (i : O) :
    F.stage i = (fun x => B x ∨ ∃ j, R.lt j i ∧ F.next (F.stage j) x) := by
  unfold stage
  rw [WellFounded.fix_eq]
  funext x
  apply propext
  constructor
  · rintro (h | ⟨j, hj, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨j, hj, h⟩
  · rintro (h | ⟨j, hj, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨j, hj, h⟩

theorem base_sub (i : O) : sub B (F.stage i) := by
  rw [F.stage_eq i]
  exact fun _ h => Or.inl h

theorem next_sub {i j : O} (h : R.lt i j) : sub (F.next (F.stage i)) (F.stage j) := by
  rw [F.stage_eq j]
  exact fun _ hx => Or.inr ⟨i, h, hx⟩

theorem stage_model (i : O) : F.model (F.stage i) := by
  refine R.wf.induction (C := fun j => F.model (F.stage j)) i ?_
  intro j ih
  rw [F.stage_eq j]
  exact F.unions j (fun k => F.next (F.stage k))
    (fun k hk => (F.next_spec (ih k hk)).1)
    (fun k hk => (F.base_sub k).trans (F.next_spec (ih k hk)).2.1)
    (fun _ k h hk => (F.next_sub h).trans (F.next_spec (ih k hk)).2.1)

/-- Equation (†): no new old-window elements beyond the stem. -/
theorem protected_window (i : O) (x : D) (hl : L x) (hx : F.stage i x) : B x := by
  revert hx
  refine R.wf.induction (C := fun j => F.stage j x → B x) i ?_
  intro j ih
  rw [F.stage_eq j]
  rintro (h | ⟨k, hk, hx⟩)
  · exact h
  · exact ih k hk ((F.next_spec (F.stage_model k)).2.2.1 x hl hx)

noncomputable def height (i : O) : O := F.bound (F.stage i)

theorem height_increasing (i j : O) (lt : R.lt i j) : R.lt (F.height i) (F.height j) := by
  obtain ⟨a, ha, hm⟩ := (F.next_spec (F.stage_model i)).2.2.2
  exact R.lt_le ha ((F.bounded _ (F.stage_model j)).1 a (F.next_sub lt _ hm))

theorem height_continuous (i : O) (lim : R.Limit i) (b : O)
    (upper : ∀ j, R.lt j i → R.le (F.height j) b) : R.le (F.height i) b := by
  apply (F.bounded _ (F.stage_model i)).2
  intro a ha
  have aux (j : O) (hj : R.lt j i) (hj' : F.stage j (ord a)) : R.le a b :=
    R.le_trans ((F.bounded _ (F.stage_model j)).1 a hj') (upper j hj)
  change F.stage i (ord a) at ha
  rw [F.stage_eq i] at ha
  rcases ha with hb | ⟨k, hk, hm⟩
  · obtain ⟨j, h⟩ := lim.1
    exact aux j h (F.base_sub j _ hb)
  · obtain ⟨j, hkj, hji⟩ := lim.2 k hk
    exact aux j hji (F.next_sub hkj _ hm)

/-- Stationarity gives a stage; cofinality ω allows a countable thinning
which retains the very same supremum in any intermediate hull. -/
theorem hit {S : Region O} (meets : R.MeetsClubs S) (cof : ∀ i, S i → R.CofOmega i) :
    ∃ i, S (F.height i) ∧ ∃ a : Nat → O, (∀ n, F.stage i (ord (a n))) ∧
      ∀ Z : Region D, (∀ n, Z (ord (a n))) → sub Z (F.stage i) →
        R.IsSup (fun j => Z (ord j)) (F.height i) := by
  obtain ⟨i, hi⟩ := meets F.height F.height_increasing F.height_continuous
  obtain ⟨a, ha, h⟩ := R.thin (F.bounded _ (F.stage_model i)) (cof _ hi)
  exact ⟨i, hi, a, ha, fun Z hz hz' => h (fun j => Z (ord j)) hz (fun _ => hz' _)⟩

end Iteration
end UltimateL.StationaryChain

