import UltimateL_WoodinIssue30FullProduct
/-!
# Issue 30: Łoś for the project's named-variable first-order formulas

There is no appeal to a truth predicate internal to any of the
structures. This induction is on the given external finite formula.
-/
namespace UltimateL.Intro.WeakCollapse.FiniteShell
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.RankMarker

namespace Ultra
variable {ι : Type} (U : Ultra ι) (M : ι → Structure.{0})


variable {n : Nat}
def joint (ρ : ∀ i, Env (M i) n) : Env (U.product M) n :=
  ⟨fun j => U.give M (fun i => (ρ i).bound j),fun j => U.give M (fun i => (ρ i).free j)⟩

theorem joint_term (ρ : ∀ i, Env (M i) n) (t : Term n) :
    Definitional.Term.eval (U.joint M ρ) t =
      U.give M (fun i => Definitional.Term.eval (ρ i) t) := by
  cases t <;> rfl

theorem joint_push (ρ : ∀ i, Env (M i) n) (x : Row M) :
    (U.joint M ρ).push (U.give M x) = U.joint M (fun i => (ρ i).push (x i)) := by
  unfold joint Env.push
  rw [Env.mk.injEq]
  exact ⟨funext (Fin.cases rfl (fun _ => rfl)),rfl⟩

theorem joint_onto (ρ : Env (U.product M) n) : ∃ a, U.joint M a = ρ := by
  obtain ⟨b,hb⟩ := Classical.axiomOfChoice (fun j => U.rep M (ρ.bound j))
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice (fun j => U.rep M (ρ.free j))
  refine ⟨fun i => ⟨fun j => b j i,fun j => f j i⟩,?_⟩
  cases ρ
  unfold joint
  rw [Env.mk.injEq]
  exact ⟨funext hb,funext hf⟩

theorem forall_give (P : (U.product M).Domain → Prop) :
    (∀ z, P z) ↔ ∀ x, P (U.give M x) := by
  refine ⟨fun h x => h _,?_⟩
  intro h z
  obtain ⟨x,rfl⟩ := U.rep M z
  exact h x

theorem exists_give (P : (U.product M).Domain → Prop) :
    (∃ z, P z) ↔ ∃ x, P (U.give M x) := by
  refine ⟨?_,fun ⟨x,h⟩ => ⟨_,h⟩⟩
  rintro ⟨z,h⟩
  obtain ⟨x,rfl⟩ := U.rep M z
  exact ⟨x,h⟩

set_option maxHeartbeats 1600000 in
theorem los (φ : Formula 1 n) (ρ : ∀ i, Env (M i) n) :
    Formula.satisfies (U.joint M ρ) φ ↔ U.large (fun i => Formula.satisfies (ρ i) φ) := by
  induction φ with
  | falsum =>
    simp only [Formula.satisfies_falsum_iff]
    exact ⟨False.elim,U.proper⟩
  | truth =>
    simp only [Formula.satisfies_truth_iff]
    exact ⟨fun _ => U.all (fun _ => trivial),fun _ => trivial⟩
  | mem a b =>
    simp only [Formula.satisfies_mem_iff,U.joint_term]
    exact U.give_mem M
  | atom r h t =>
    cases r with
    | extensionalEq =>
      simp only [Formula.satisfies_atom_extensionalEq_iff,U.joint_term]
      rw [U.forall_give M,U.forall_iff (fun i => (M i).nonempty)]
      exact forall_congr' fun _ => (U.iff _ _).symm
    | subset =>
      simp only [Formula.satisfies_atom_subset_iff,U.joint_term]
      rw [U.forall_give M,U.forall_iff (fun i => (M i).nonempty)]
      exact forall_congr' fun _ => (U.imp _ _).symm
  | neg a ih =>
    simp only [Formula.satisfies_neg_iff,ih,U.neg]
  | conj a b ih jh =>
    simp only [Formula.satisfies_conj_iff,ih,jh,U.conj]
  | disj a b ih jh =>
    simp only [Formula.satisfies_disj_iff,ih,jh,U.disj]
  | imp a b ih jh =>
    simp only [Formula.satisfies_imp_iff,ih,jh,U.imp]
  | iff a b ih jh =>
    simp only [Formula.satisfies_iff_iff,ih,jh,U.iff]
  | forallE φ ih =>
    simp only [Formula.satisfies_forall_iff]
    rw [U.forall_give M,U.forall_iff (fun i => (M i).nonempty)]
    exact forall_congr' fun x => (U.joint_push M ρ x) ▸ ih (fun i => (ρ i).push (x i))
  | existsE φ ih =>
    simp only [Formula.satisfies_exists_iff]
    rw [U.exists_give M,U.exists_iff (fun i => (M i).nonempty)]
    exact exists_congr fun x => (U.joint_push M ρ x) ▸ ih (fun i => (ρ i).push (x i))


theorem models (T : YesMetaZFC.SetTheory.Theory) (ext : ∀ i, Extensional (M i))
    (axioms : ∀ s, T s → U.large (fun i => (M i).SatisfiesSentence s)) :
    (U.product M).Models T := by
  refine ⟨U.product_ext M ext,?_⟩
  intro s ts
  rw [Structure.satisfiesSentence_iff]
  intro f
  obtain ⟨ρ,eq⟩ := U.joint_onto M (⟨Fin.elim0,f⟩ : Env (U.product M) 0)
  rw [← eq,U.los]
  apply U.mono (axioms s ts)
  intro i h
  have law := (Structure.satisfiesSentence_iff _ _).mp h (ρ i).free
  have same : (⟨Fin.elim0,(ρ i).free⟩ : Env (M i) 0) = ρ i := by
    cases e : ρ i
    rw [Env.mk.injEq]
    exact ⟨funext fun t => t.elim0,rfl⟩
  rw [same] at law
  exact law

variable {M} {N : ι → Structure.{0}}
theorem elementary (k : ∀ i, (M i).Domain → (N i).Domain)
    (correct : ∀ {m} (φ : Formula 1 m), Definitional.Formula.FreeClosed φ →
      U.large (fun i => ∀ ρ, Formula.satisfies ρ φ ↔ Formula.satisfies (image_env_l (k i) ρ) φ)) :
    Elementary (U.liftMap k) := by
  intro n φ hc ρ
  obtain ⟨t,rfl⟩ := U.joint_onto M ρ
  have eq : image_env_l (U.liftMap k) (U.joint M t) =
      U.joint N (fun i => image_env_l (k i) (t i)) := rfl
  rw [eq,U.los,U.los]
  exact (U.iff _ _).mp (U.mono (correct φ hc) (fun i h => h (t i)))

#print axioms los
#print axioms models
#print axioms elementary
end Ultra
end UltimateL.Intro.WeakCollapse.FiniteShell
