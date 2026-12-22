import UltimateL_CaptureZFC
import YesMetaZFC.Model.SetTheory.Nonstandard.StandardCut

/-!
# Standard formulas for finite tuples and evaluation inside elementary models

The only pairing convention used here is the upstream Kuratowski one.
To avoid assuming that a small elementary model contains all of its
internally finite tuples, the tuple lemma explicitly uses ω-standardness.
-/

namespace UltimateL.CaptureModel
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal
open UltimateL.Prelim

universe u
variable {M : Structure.{u}} {r : M.Domain → M.Domain → Prop}
    {A X x y z g s ω n : M.Domain} {k m : Nat}

def definableIn (M : Structure.{u}) (r : M.Domain → M.Domain → Prop)
    (A X x : M.Domain) : Prop :=
  ∃ k, ∃ φ : Form (k + 1), ∃ a : Fin k → M.Domain,
    (∀ i, M.mem (a i) X) ∧ M.mem x A ∧ Sat M r A φ (push x a) ∧
      ∀ z, M.mem z A → Sat M r A φ (push z a) → z = x

theorem mem_of_definable (e : Elem M r A X) (h : definableIn M r A X x) :
    M.mem x X := by
  obtain ⟨_, φ, a, ha, hx, hs, unique⟩ := h
  obtain ⟨z, hz, hf⟩ := (tarskiVaught M r A X e.1).mp e φ a ha ⟨x, hx, hs⟩
  exact unique z (e.1 _ hz) hf ▸ hz

private def disjF (φ ψ : Form k) : Form k := .neg (.conj (.neg φ) (.neg ψ))
private def iffF (φ ψ : Form k) : Form k :=
  .conj (.neg (.conj φ (.neg ψ))) (.neg (.conj ψ (.neg φ)))
private def allF (φ : Form (k + 1)) : Form k := .neg (.ex (.neg φ))

private theorem disjSat (φ ψ : Form k) (a : Fin k → M.Domain) :
    Sat M r A (disjF φ ψ) a ↔ Sat M r A φ a ∨ Sat M r A ψ a := by
  simp only [disjF, Sat]
  constructor
  · intro h
    by_cases hp : Sat M r A φ a
    · exact Or.inl hp
    · exact Or.inr (Classical.byContradiction (fun hq => h ⟨hp, hq⟩))
  · exact fun h hn => h.elim hn.1 hn.2

private theorem iffSat (φ ψ : Form k) (a : Fin k → M.Domain) :
    Sat M r A (iffF φ ψ) a ↔ (Sat M r A φ a ↔ Sat M r A ψ a) := by
  simp only [iffF, Sat]
  exact ⟨fun h => ⟨fun hp => Classical.byContradiction (fun hq => h.1 ⟨hp, hq⟩),
    fun hq => Classical.byContradiction (fun hp => h.2 ⟨hq, hp⟩)⟩,
    fun h => ⟨fun t => t.2 (h.mp t.1), fun t => t.2 (h.mpr t.1)⟩⟩

private theorem allSat (φ : Form (k + 1)) (a : Fin k → M.Domain) :
    Sat M r A (allF φ) a ↔ ∀ t, M.mem t A → Sat M r A φ (push t a) := by
  simp only [allF, Sat]
  exact ⟨fun h t ht => Classical.byContradiction (fun no => h ⟨t, ht, no⟩),
    fun h ⟨t, ht, no⟩ => no (h t ht)⟩

private def oneOf (i : Fin k) : {m : Nat} → (Fin m → Fin k) → Form k
  | 0, _ => .neg (.eq i i)
  | _ + 1, f => disjF (.eq i (f 0)) (oneOf i (fun j => f j.succ))

private theorem oneOfSat (i : Fin k) (f : Fin m → Fin k) (a : Fin k → M.Domain) :
    Sat M r A (oneOf i f) a ↔ ∃ j, a i = a (f j) := by
  induction m with
  | zero =>
    simp only [oneOf, Sat]
    exact ⟨fun h => (h True.intro).elim, fun ⟨j, _⟩ => Fin.elim0 j⟩
  | succ m ih =>
    rw [oneOf, disjSat, Sat, ih, Fin.exists_fin_succ]

private def finiteF (k : Nat) : Form (k+1) :=
  allF (iffF (.mem 0 1) (oneOf 0 (fun j : Fin k => j.succ.succ)))

private theorem finiteSat (tr : M.TransitiveSet A) (hx : M.mem x A)
    (a : Fin k → M.Domain) (ha : ∀ i, M.mem (a i) A) :
    Sat M r A (finiteF k) (push x a) ↔ ∀ y, M.mem y x ↔ ∃ i, y = a i := by
  simp only [finiteF, allSat, iffSat, oneOfSat, Sat, push_zero, push_succ]
  constructor
  · intro h y
    constructor
    · exact fun hy => (h y (tr x hx y hy)).mp hy
    · rintro ⟨i, rfl⟩
      exact (h (a i) (ha i)).mpr ⟨i, rfl⟩
  · exact fun h y _ => h y

/-- Finite set closure is deduced from the actual formula defining the set. -/
theorem finite_mem (he : Extensional M) (e : Elem M r A X)
    (tr : M.TransitiveSet A) (hx : M.mem x A)
    (a : Fin k → M.Domain) (ha : ∀ i, M.mem (a i) X)
    (spec : ∀ y, M.mem y x ↔ ∃ i, y = a i) : M.mem x X := by
  have ha' := fun i => e.1 _ (ha i)
  refine mem_of_definable e ⟨k, finiteF k, a, ha, hx,
    (finiteSat tr hx a ha').mpr spec, ?_⟩
  intro z hz hs
  exact he.eq_of_spec_l ((finiteSat tr hz a ha').mp hs) spec

/-- Every standard numeral which lies in A is in X. No assumption ω ∈ X. -/
theorem numeral_mem (K : M.Models KP) (e : Elem M r A X)
    (tr : M.TransitiveSet A) (hx : M.mem x A) (num : Num_d k x) :
    M.mem x X := by
  induction k using Nat.strongRecOn generalizing x with
  | ind k ih =>
    obtain ⟨a, ha⟩ := Classical.axiomOfChoice
      (fun i : Fin k => num_exists_l K i.val)
    have mem (i : Fin k) : M.mem (a i) x :=
      (num_members_l K.1 num).mpr ⟨i, ha i⟩
    refine finite_mem K.1 e tr hx a
      (fun i => ih i.val i.isLt (tr x hx _ (mem i)) (ha i)) ?_
    intro y
    refine (num_members_l K.1 num).trans ⟨?_, ?_⟩
    · rintro ⟨i, hy⟩
      exact ⟨i, num_unique_l K.1 hy (ha i)⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i, ha i⟩

private def pairF (p i j : Fin k) : Form k :=
  allF (iffF (.mem 0 p.succ) (disjF (.eq 0 i.succ) (.eq 0 j.succ)))

private theorem pairSat (tr : M.TransitiveSet A) (a : Fin k → M.Domain)
    (p i j : Fin k) (hp : M.mem (a p) A) (hi : M.mem (a i) A) (hj : M.mem (a j) A) :
    Sat M r A (pairF p i j) a ↔ Pair_d M (a p) (a i) (a j) := by
  simp only [pairF, allSat, iffSat, disjSat, Sat, push_zero, push_succ, Pair_d]
  constructor
  · intro h z
    constructor
    · exact fun hz => (h z (tr _ hp z hz)).mp hz
    · intro hor
      have hz : M.mem z A := hor.elim (fun eq => eq.symm ▸ hi) (fun eq => eq.symm ▸ hj)
      exact (h z hz).mpr hor
  · exact fun h z _ => h z

private theorem pair_mem (he : Extensional M) (e : Elem M r A X)
    (tr : M.TransitiveSet A) (hz : M.mem z A) (hx : M.mem x X) (hy : M.mem y X)
    (p : Pair_d M z x y) : M.mem z X := by
  let a : Fin 2 → M.Domain := push x (fun _ => y)
  have ha : ∀ i, M.mem (a i) X := push_mem hx (fun _ => hy)
  have eq t (ht : M.mem t A) : Sat M r A (pairF 0 1 2) (push t a) ↔ Pair_d M t x y := by
    exact pairSat tr (push t a) 0 1 2 ht (e.1 _ hx) (e.1 _ hy)
  refine mem_of_definable e ⟨2, pairF 0 1 2, a, ha, hz, (eq z hz).mpr p, ?_⟩
  intro t ht hs
  exact he.eq_of_spec_l ((eq t ht).mp hs) p

private theorem kpair_mem (he : Extensional M) (e : Elem M r A X)
    (tr : M.TransitiveSet A) (hz : M.mem z A) (hx : M.mem x X) (hy : M.mem y X)
    (p : KPair_d M z x y) : M.mem z X := by
  obtain ⟨t, u, ht, hu, hz'⟩ := p
  have th : M.mem t A := tr z hz t ((hz' t).mpr (Or.inl rfl))
  have uh : M.mem u A := tr z hz u ((hz' u).mpr (Or.inr rfl))
  have ht' : Pair_d M t x x := fun v => (ht v).trans
    ⟨Or.inl, fun h => h.elim id id⟩
  exact pair_mem he e tr hz (pair_mem he e tr th hx hx ht')
    (pair_mem he e tr uh hx hy hu) hz'

/-- Variables before the three quantifiers: output z, input x, graph g.
After them: u, t, p, z, x, g. -/
def edgeF : Form 3 :=
  .ex (.conj (.mem 0 3) (.ex (.ex
    (.conj (pairF 1 4 4) (.conj (pairF 0 4 3) (pairF 2 1 0))))))

def edgeArgs (z x g : M.Domain) : Fin 3 → M.Domain :=
  push z (push x (fun _ => g))

theorem edgeSat (K : M.Models KP) (tr : M.TransitiveSet A)
    (hx : M.mem x A) (hg : M.mem g A) (hz : M.mem z A) :
    Sat M r A edgeF (edgeArgs z x g) ↔ M.PairMember (kp_pair_l K) x z g := by
  let args (p t u : M.Domain) := push u (push t (push p (edgeArgs z x g)))
  have read (p t u : M.Domain) (hp : M.mem p A) (ht : M.mem t A) (hu : M.mem u A) :
      Sat M r A (.conj (pairF 1 4 4) (.conj (pairF 0 4 3) (pairF 2 1 0))) (args p t u) ↔
        M.IsSingletonOf t x ∧ Pair_d M u x z ∧ Pair_d M p t u := by
    have sing : Pair_d M t x x ↔ M.IsSingletonOf t x :=
      ⟨fun h v => (h v).trans ⟨fun a => a.elim id id, Or.inl⟩,
       fun h v => (h v).trans ⟨Or.inl, fun a => a.elim id id⟩⟩
    rw [Sat, Sat]
    exact and_congr ((pairSat tr (args p t u) 1 4 4 ht hx hx).trans sing)
      (and_congr (pairSat tr (args p t u) 0 4 3 hu hx hz)
        (pairSat tr (args p t u) 2 1 0 hp ht hu))
  simp only [edgeF, Sat]
  constructor
  · rintro ⟨p, hp, pg, t, ht, u, hu, h1, h2, h3⟩
    exact ⟨p, ⟨t, u, (read p t u hp ht hu).mp ⟨h1,h2,h3⟩⟩, pg⟩
  · rintro ⟨p, ⟨t, u, ht, hu, hpair⟩, pg⟩
    have pA := tr g hg p pg
    have tA := tr p pA t ((hpair t).mpr (Or.inl rfl))
    have uA := tr p pA u ((hpair u).mpr (Or.inr rfl))
    exact ⟨p, pA, pg, t, tA, u, uA, (read p t u pA tA uA).mpr ⟨ht, hu, hpair⟩⟩

/-- Function values are recovered by a formula, not an extra closure axiom. -/
theorem graph_value_mem (K : M.Models KP) (e : Elem M r A X)
    (tr : M.TransitiveSet A) (hx : M.mem x X) (hg : M.mem g X)
    (fn : M.IsSetFunction (kp_pair_l K) g) (edge : M.PairMember (kp_pair_l K) x z g) :
    M.mem z X := by
  have gA := e.1 g hg
  have xA := e.1 x hx
  have zA : M.mem z A := by
    obtain ⟨p, ⟨t, u, _, up, pp⟩, pg⟩ := edge
    exact tr u (tr p (tr g gA p pg) u ((pp u).mpr (Or.inr rfl))) z ((up z).mpr (Or.inr rfl))
  refine mem_of_definable e ⟨2, edgeF, push x (fun _ => g), push_mem hx (fun _ => hg),
    zA, (edgeSat K tr xA gA zA).mpr edge, ?_⟩
  intro y hy hs
  exact fn.2 x y z ((edgeSat K tr xA gA hy).mp hs) edge

/-- A Kuratowski-coded finite sequence s inside A whose values all lie
in X belongs to X, when the index set really is a standard numeral. -/
theorem tuple_mem (K : M.Models KP) (e : Elem M r A X)
    (tr : M.TransitiveSet A) (hs : M.mem s A) (hn : Num_d k n)
    (fn : M.IsSetFunctionFromTo (kp_pair_l K) s n X) : M.mem s X := by
  obtain ⟨a, ha⟩ := Classical.axiomOfChoice (fun i : Fin k => num_exists_l K i.val)
  have hc (i : Fin k) : M.mem (a i) n := (num_members_l K.1 hn).mpr ⟨i, ha i⟩
  have pick (i : Fin k) : ∃ p, M.mem p s ∧ ∃ y, M.mem y X ∧ KPair_d M p (a i) y := by
    obtain ⟨y, hy, p, pair, ps⟩ := fn.2.2 _ (hc i)
    exact ⟨p, ps, y, hy, pair⟩
  obtain ⟨p, hp⟩ := Classical.axiomOfChoice pick
  refine finite_mem K.1 e tr hs p ?_ ?_
  · intro i
    obtain ⟨ps, y, hy, pair⟩ := hp i
    have pA := tr _ hs _ ps
    have aA : M.mem (a i) A := by
      obtain ⟨t, u, ht, _, htu⟩ := pair
      exact tr _ (tr _ pA _ ((htu t).mpr (Or.inl rfl))) _ ((ht _).mpr rfl)
    exact kpair_mem K.1 e tr pA (numeral_mem K e tr aA (ha i)) hy pair
  · intro z
    constructor
    · intro hz
      obtain ⟨j, y, zy⟩ := fn.1.1 z hz
      have jn := fn.input_mem_of_pairMember (show M.PairMember (kp_pair_l K) j y s from ⟨z, zy, hz⟩)
      obtain ⟨i, hi⟩ := (num_members_l K.1 hn).mp jn
      obtain rfl := num_unique_l K.1 hi (ha i)
      obtain ⟨ps, v, _, pair⟩ := hp i
      have eq := fn.1.2 _ y v ⟨z, zy, hz⟩ ⟨_, pair, ps⟩
      subst v
      exact ⟨i, kpair_unique_l M K.1 zy pair⟩
    · rintro ⟨i, rfl⟩
      exact (hp i).1

/-- The low-rank implication used in Claims 2.6.1 and 2.8.2.
The graph g is definable upstairs from X. It is evaluated downstairs
inside Y, because X ∩ B ⊆ Y and the input coordinates belong to Y. -/
theorem restricted_value_mem {B Y : M.Domain} {r' : M.Domain → M.Domain → Prop}
    (K : M.Models KP) (ex : Elem M r A X) (ey : Elem M r' B Y)
    (tr : M.TransitiveSet B) (contain : ∀ v, M.mem v X → M.mem v B → M.mem v Y)
    (std : Omega_std_d ω) (hn : M.mem n ω)
    (arg : M.IsSetFunctionFromTo (kp_pair_l K) s n Y)
    (code : definableIn M r A X g) (hg : M.mem g B)
    (fn : M.IsSetFunction (kp_pair_l K) g) (edge : M.PairMember (kp_pair_l K) s z g) :
    M.mem z Y := by
  have gy := contain _ (mem_of_definable ex code) hg
  have sB : M.mem s B := by
    obtain ⟨p, ⟨t, u, ht, _, pp⟩, pg⟩ := edge
    exact tr _ (tr p (tr g hg p pg) _ ((pp t).mpr (Or.inl rfl))) _ ((ht _).mpr rfl)
  obtain ⟨k, num⟩ := std n hn
  exact graph_value_mem K ey tr (tuple_mem K ey tr sB num arg) gy fn edge

end UltimateL.CaptureModel
