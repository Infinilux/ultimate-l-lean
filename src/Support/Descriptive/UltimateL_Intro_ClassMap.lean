import YesMetaZFC.SetTheory.InnerModel.TransitiveClass
import YesMetaZFC.SetTheory.Definitional.Project.Predicate

/-!
# Uniform relativization to a definable transitive class

This compiler takes only a unary class definition with one parameter and
the input formula. It does not take a model, a satisfaction predicate or a
truth value. Its correctness applies to all full membership embeddings
having the indicated range; elementary embeddings are not required.
-/

namespace UltimateL.Intro
open YesMetaZFC.SetTheory Definitional.Project
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}

def Member (χ : UnarySchema 1) (a x : M.Domain) : Prop :=
  χ.denote ⟨fun _ => a, fun _ => a⟩ x

structure ClassMap (χ : UnarySchema 1) (a : M.Domain) (e : N.Domain → M.Domain) : Prop where
  inj : Function.Injective e
  full : ∀ x y, M.mem y (e x) ↔ ∃ z, N.mem z x ∧ e z = y
  range : ∀ y, Member (M := M) χ a y ↔ ∃ x, e x = y

noncomputable def guard_m (χ : UnarySchema 1) {d} (a x : Term d) : Formula 1 d :=
  pred_m χ (fun _ => a) x

@[simp] theorem guard_closed (χ : UnarySchema 1) {d} (a x : Term d)
    (ha : a.freeSupport = []) (hx : x.freeSupport = []) : (guard_m χ a x).FreeClosed :=
  pred_m_freeClosed _ _ _ (fun _ => ha) hx

theorem guard_sat (χ : UnarySchema 1) {d} (ρ : Env M d) (a x : Term d) :
    Formula.satisfies ρ (guard_m χ a x) ↔ Member (M := M) χ (a.eval ρ) (x.eval ρ) :=
  pred_anchor_l χ ρ (fun _ => a) x a

noncomputable def rel (χ : UnarySchema 1) :
    {n d : Nat} → Formula 1 n → Term d → (Fin n → Term d) → Formula 1 d
  | _, _, .falsum, _, _ => .falsum
  | _, _, .truth, _, _ => .truth
  | _, _, .mem s t, _, e => .mem (s.bind e) (t.bind e)
  | _, _, .atom r h t, _, e => .atom r h (t.bind e)
  | _, _, .neg p, a, e => .neg (rel χ p a e)
  | _, _, .conj p q, a, e => .conj (rel χ p a e) (rel χ q a e)
  | _, _, .disj p q, a, e => .disj (rel χ p a e) (rel χ q a e)
  | _, _, .imp p q, a, e => .imp (rel χ p a e) (rel χ q a e)
  | _, _, .iff p q, a, e => .iff (rel χ p a e) (rel χ q a e)
  | _, _, .existsE p, a, e => .existsE (.conj (guard_m χ a.weaken .newest)
      (rel χ p a.weaken (Fin.cases .newest fun i => (e i).weaken)))
  | _, _, .forallE p, a, e => .forallE (.imp (guard_m χ a.weaken .newest)
      (rel χ p a.weaken (Fin.cases .newest fun i => (e i).weaken)))

theorem rel_closed (χ : UnarySchema 1) {n d} (φ : Formula 1 n)
    (hc : φ.FreeClosed) (a : Term d) (t : Fin n → Term d)
    (ca : a.freeSupport = []) (ct : ∀ i, (t i).freeSupport = []) :
    (rel χ φ a t).FreeClosed := by
  induction φ generalizing d with
  | falsum | truth => trivial
  | mem s u => exact (Definitional.Formula.freeClosed_bind_iff_of_closed t ct (.mem s u)).mpr hc
  | atom r h ts => exact (Definitional.Formula.freeClosed_bind_iff_of_closed t ct (.atom r h ts)).mpr hc
  | neg p ih => exact ih hc a t ca ct
  | conj p q ih jh | disj p q ih jh | imp p q ih jh | iff p q ih jh =>
    exact ⟨ih hc.1 a t ca ct, jh hc.2 a t ca ct⟩
  | existsE p ih | forallE p ih =>
    have ha : a.weaken.freeSupport = [] := by simpa using ca
    exact ⟨guard_closed χ a.weaken .newest ha rfl,
      ih hc a.weaken (Fin.cases .newest fun i => (t i).weaken)
        ha (Fin.cases rfl fun i => by simpa using ct i)⟩

namespace ClassMap
variable {χ : UnarySchema 1} {A : M.Domain} {e : N.Domain → M.Domain}
    (h : ClassMap (M := M) (N := N) χ A e)
include h

private theorem atom_sat {n d} (p : Formula 1 n) (cp : p.FreeClosed) (dp : p.IsDelta0)
    (t : Fin n → Term d) (ρ : Env M d) (η : Env N n) (ht : ∀ i, (t i).eval ρ = e (η.bound i)) :
    Formula.satisfies ρ (p.bind t) ↔ Formula.satisfies η p := by
  rw [Formula.satisfies_bind]
  exact (Formula.closed_env_l p cp (η := image_env_l e η) (funext ht)).trans
    (delta0_image_l e h.inj h.full dp η).symm

theorem rel_sat {n d} (p : Formula 1 n) (cp : p.FreeClosed)
    (a : Term d) (t : Fin n → Term d) (ρ : Env M d) (η : Env N n)
    (ha : a.eval ρ = A) (ht : ∀ i, (t i).eval ρ = e (η.bound i)) :
    Formula.satisfies ρ (rel χ p a t) ↔ Formula.satisfies η p := by
  induction p generalizing d with
  | falsum | truth => exact Iff.rfl
  | mem s u => exact h.atom_sat (.mem s u) cp (.mem ..) t ρ η ht
  | atom r g ts => exact h.atom_sat (.atom r g ts) cp (.atom ..) t ρ η ht
  | neg p ih => exact not_congr (ih cp a t ρ η ha ht)
  | conj p q ih jh => exact and_congr (ih cp.1 a t ρ η ha ht) (jh cp.2 a t ρ η ha ht)
  | disj p q ih jh => exact or_congr (ih cp.1 a t ρ η ha ht) (jh cp.2 a t ρ η ha ht)
  | imp p q ih jh => exact imp_congr (ih cp.1 a t ρ η ha ht) (jh cp.2 a t ρ η ha ht)
  | iff p q ih jh => exact iff_congr (ih cp.1 a t ρ η ha ht) (jh cp.2 a t ρ η ha ht)
  | existsE p ih | forallE p ih =>
    have body (x : N.Domain) :=
      ih cp a.weaken (Fin.cases .newest fun i => (t i).weaken) (ρ.push (e x)) (η.push x)
        (by simpa using ha)
        (Fin.cases rfl fun i => (Definitional.Term.eval_weaken ρ (e x) (t i)).trans (ht i))
    have guard (y : M.Domain) :
        Formula.satisfies (ρ.push y) (guard_m χ a.weaken .newest) ↔ ∃ x, e x = y := by
      rw [guard_sat, Definitional.Term.eval_weaken, ha]
      exact h.range y
    first
    | simp only [rel, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff, guard]
      exact ⟨fun ⟨_, ⟨x, rfl⟩, hx⟩ => ⟨x, (body x).mp hx⟩,
        fun ⟨x, hx⟩ => ⟨e x, ⟨x, rfl⟩, (body x).mpr hx⟩⟩
    | simp only [rel, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff, guard]
      exact ⟨fun g x => (body x).mp (g _ ⟨x, rfl⟩),
        fun g y hy => hy.elim fun x eq => eq ▸ (body x).mpr (g x)⟩

theorem sentence {d} (φ : Sentence) (ρ : Env M d) (a : Term d) (ha : a.eval ρ = A) :
    Formula.satisfies ρ (rel χ φ.formula a Fin.elim0) ↔ N.SatisfiesSentence φ := by
  rw [Structure.satisfiesSentence_iff]
  refine ⟨fun hφ f => (h.rel_sat φ.formula φ.freeClosed a Fin.elim0 ρ
    ⟨Fin.elim0, f⟩ ha (fun i => i.elim0)).mp hφ, ?_⟩
  obtain ⟨x⟩ := N.nonempty
  exact fun hφ => (h.rel_sat φ.formula φ.freeClosed a Fin.elim0 ρ
    ⟨Fin.elim0, fun _ => x⟩ ha (fun i => i.elim0)).mpr (hφ (fun _ => x))

end ClassMap
end UltimateL.Intro
