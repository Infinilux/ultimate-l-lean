import YesMetaZFC.Model.SetTheory.Reflection.TransitiveSequence
import YesMetaZFC.Model.SetTheory.Source.Basic
import UltimateL_PrelimCutTransfer

/-! # Project formulas in the elementary-submodel language
Pure membership formulas are expanded through the upstream stage-zero
compiler.  A representation need only preserve membership both ways and
cover the indicated carrier; no model-theoretic axiom is assumed.
-/
namespace UltimateL.Prelim
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.Model.Forcing.Internal
open YesMetaZFC.SetTheory.Internal

universe u v
variable {M : Structure.{u}} {N : Structure.{v}} {A X : M.Domain}
  {r : M.Domain → M.Domain → Prop} {n : Nat}

/-- A presentation of the reduct to the language of membership. -/
structure Presents (M : Structure.{u}) (N : Structure.{v})
    (A : M.Domain) (f : N.Domain → M.Domain) : Prop where
  mem : ∀ x y, N.mem x y ↔ M.mem (f x) (f y)
  range : ∀ a, M.mem a A ↔ ∃ x, f x = a

variable {f : N.Domain → M.Domain}

theorem Presents.inside (h : Presents M N A f) (x) : M.mem (f x) A :=
  (h.range _).mpr ⟨x,rfl⟩

theorem push_bound (f : N.Domain → M.Domain) (ρ : Env N n) (x : N.Domain) :
    (fun i => f ((ρ.push x).bound i)) = push (f x) (fun i => f (ρ.bound i)) := by
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  simp only [Env.push, fin_cases_succ, push_succ]

theorem Form.readbackCore (φ : Formula 0 n) (closed : φ.FreeClosed) :
    ∃ ψ : Form n, ∀ {A : M.Domain} {f : N.Domain → M.Domain},
      Presents M N A f → ∀ ρ : Env N n,
        Definitional.Semantics.satisfies Semantics.interpretation ρ φ ↔
          Sat M r A ψ (fun i => f (ρ.bound i)) := by
  induction φ <;> simp only [Definitional.Formula.FreeClosed] at closed
  case falsum =>
    refine ⟨.ex (.neg (.eq 0 0)), ?_⟩
    intros
    simp [Definitional.Semantics.satisfies, Sat]
  case truth =>
    refine ⟨.neg (.ex (.neg (.eq 0 0))), ?_⟩
    intros
    simp [Definitional.Semantics.satisfies, Sat]
  case atom _ lt _ => exact (Nat.not_lt_zero _ lt).elim
  case mem s t =>
    cases s <;> cases t <;> simp [Definitional.Term.freeSupport] at closed
    case bound.bound i j =>
      refine ⟨.mem i j, ?_⟩
      intro A f h ρ
      exact h.mem (ρ.bound i) (ρ.bound j)
  case neg φ ih =>
    obtain ⟨p,hp⟩ := ih closed
    refine ⟨.neg p, ?_⟩
    intro A f h ρ
    exact not_congr (hp h ρ)
  case conj φ χ ih jh =>
    obtain ⟨p,hp⟩ := ih closed.1
    obtain ⟨q,hq⟩ := jh closed.2
    refine ⟨.conj p q, ?_⟩
    intro A f h ρ
    exact and_congr (hp h ρ) (hq h ρ)
  case disj φ χ ih jh =>
    obtain ⟨p,hp⟩ := ih closed.1
    obtain ⟨q,hq⟩ := jh closed.2
    refine ⟨.neg (.conj (.neg p) (.neg q)), ?_⟩
    intro A f h ρ
    simp only [Definitional.Semantics.satisfies, hp h ρ, hq h ρ, Sat]
    constructor
    · rintro (u | v) w
      · exact w.1 u
      · exact w.2 v
    · intro hne
      exact Classical.byContradiction fun hnot =>
        hne ⟨fun u => hnot (.inl u), fun v => hnot (.inr v)⟩
  case imp φ χ ih jh =>
    obtain ⟨p,hp⟩ := ih closed.1
    obtain ⟨q,hq⟩ := jh closed.2
    refine ⟨.neg (.conj p (.neg q)), ?_⟩
    intro A f h ρ
    simp only [Definitional.Semantics.satisfies, hp h ρ, hq h ρ, Sat]
    simp [not_and]
  case iff φ χ ih jh =>
    obtain ⟨p,hp⟩ := ih closed.1
    obtain ⟨q,hq⟩ := jh closed.2
    refine ⟨.conj (.neg (.conj p (.neg q))) (.neg (.conj q (.neg p))), ?_⟩
    intro A f h ρ
    simp only [Definitional.Semantics.satisfies, hp h ρ, hq h ρ, Sat]
    simp [not_and, iff_iff_implies_and_implies]
  case forallE φ ih =>
    obtain ⟨p,hp⟩ := ih closed
    refine ⟨.neg (.ex (.neg p)), ?_⟩
    intro A f h ρ
    simp only [Definitional.Semantics.satisfies, Sat, not_exists, not_and, Classical.not_not]
    constructor
    · intro all y hy
      obtain ⟨x,rfl⟩ := (h.range _).mp hy
      rw [← push_bound]
      exact (hp h (ρ.push x)).mp (all x)
    · intro all x
      apply (hp h (ρ.push x)).mpr
      rw [push_bound]
      exact all _ (h.inside x)
  case existsE φ ih =>
    obtain ⟨p,hp⟩ := ih closed
    refine ⟨.ex p, ?_⟩
    intro A f h ρ
    simp only [Definitional.Semantics.satisfies, Sat]
    constructor
    · rintro ⟨x,hx⟩
      refine ⟨_, h.inside x, ?_⟩
      rw [← push_bound]
      exact (hp h (ρ.push x)).mp hx
    · rintro ⟨y,hy,hp'⟩
      obtain ⟨x,rfl⟩ := (h.range _).mp hy
      exact ⟨x,(hp h (ρ.push x)).mpr (by rw [push_bound]; exact hp')⟩


/-- Evaluate a closed Project formula in a presentation using the ambient
expanded language. The external formula is uniform in the presentation. -/
theorem Form.readback (φ : Formula 1 n) (closed : φ.FreeClosed) :
    ∃ ψ : Form n, ∀ {A : M.Domain} {f : N.Domain → M.Domain},
      Presents M N A f → ∀ ρ : Env N n,
        Formula.satisfies ρ φ ↔ Sat M r A ψ (fun i => f (ρ.bound i)) := by
  obtain ⟨ψ,read⟩ := Form.readbackCore (M:=M) (N:=N) (r:=r)
    (source_core_l φ) (source_core_closed_l φ closed)
  refine ⟨ψ,?_⟩
  intro A f h ρ
  exact (source_core_sat_l φ ρ).symm.trans (read h ρ)

/-- Witnesses for a pure membership formula with parameters from X can
be found in X, while truth is still evaluated in the original model. -/
theorem Elem.witness (el : Elem M r A X) (h : Presents M N A f)
    (φ : Formula 1 (n + 1)) (closed : φ.FreeClosed) (ρ : Env N n)
    (inX : ∀ i, M.mem (f (ρ.bound i)) X)
    (ex : ∃ x, Formula.satisfies (ρ.push x) φ) :
    ∃ x, M.mem (f x) X ∧ Formula.satisfies (ρ.push x) φ := by
  obtain ⟨ψ,read⟩ := Form.readback (M:=M) (N:=N) (r:=r) φ closed
  obtain ⟨x,hx⟩ := ex
  have s := (read h (ρ.push x)).mp hx
  rw [push_bound] at s
  obtain ⟨y,hy,sy⟩ := (tarskiVaught M r A X el.1).mp el ψ _
    inX ⟨_,h.inside x,s⟩
  obtain ⟨z,rfl⟩ := (h.range _).mp (el.1 _ hy)
  exact ⟨z,hy,(read h (ρ.push z)).mpr (by rw [push_bound]; exact sy)⟩

theorem rt_presents (ne : Nonempty {x // M.mem x A}) :
    Presents M (rt_model_l A ne) A Subtype.val :=
  ⟨fun _ _ => Iff.rfl, fun x => ⟨fun h => ⟨⟨x,h⟩,rfl⟩,
    by rintro ⟨⟨_,h⟩,rfl⟩; exact h⟩⟩

end UltimateL.Prelim
