import UltimateL_Prelim

/-!
# Elementary substructures of the two expanded algebras (Notation 2.3)

The language has two binary relations, ∈ and ◁, and equality. Constants are
handled by requiring their interpretations to belong to the submodel and
allowing arbitrary finite tuples of parameters. The formulas here are standard
(external) finite formulas. This is not a claim about *nonstandard* formula
codes of an ill-founded ambient model.
-/

namespace UltimateL.Prelim

open YesMetaZFC.SetTheory

universe u

/-- Formulas with n variables; the newest quantified variable has index 0. -/
inductive Form : Nat → Type where
  | eq {n} : Fin n → Fin n → Form n
  | mem {n} : Fin n → Fin n → Form n
  | rel {n} : Fin n → Fin n → Form n
  | neg {n} : Form n → Form n
  | conj {n} : Form n → Form n → Form n
  | ex {n} : Form (n + 1) → Form n

def push {α : Type u} {n : Nat} (x : α) (a : Fin n → α) : Fin (n + 1) → α :=
  Fin.cases x a

@[simp] theorem push_zero {α : Type u} {n : Nat} (x : α) (a : Fin n → α) :
    push x a 0 = x := rfl

@[simp] theorem push_succ {α : Type u} {n : Nat} (x : α) (a : Fin n → α) (i : Fin n) :
    push x a i.succ = a i := by simp only [push, Fin.cases_succ]

variable (M : Structure.{u}) (r : M.Domain → M.Domain → Prop)

/-- Semantic quantifiers are restricted to members of the model object A. -/
def Sat (A : M.Domain) : {n : Nat} → Form n → (Fin n → M.Domain) → Prop
  | _, .eq i j, a => a i = a j
  | _, .mem i j, a => M.mem (a i) (a j)
  | _, .rel i j, a => r (a i) (a j)
  | _, .neg φ, a => ¬ Sat A φ a
  | _, .conj φ ψ, a => Sat A φ a ∧ Sat A ψ a
  | _, .ex φ, a => ∃ x, M.mem x A ∧ Sat A φ (push x a)

/-- Elementarity for all formulas with parameters, not merely atomic harmony. -/
def Elem (A X : M.Domain) : Prop :=
  Sub M X A ∧ ∀ {n : Nat} (φ : Form n) (a : Fin n → M.Domain),
    (∀ i, M.mem (a i) X) → (Sat M r X φ a ↔ Sat M r A φ a)

variable {M r} {A X Y D T : M.Domain} {n m : Nat}

theorem push_mem {x : M.Domain} {a : Fin n → M.Domain} (hx : M.mem x X)
    (ha : ∀ i, M.mem (a i) X) : ∀ i, M.mem (push x a i) X := by
  intro i
  refine Fin.cases hx (fun j => ?_) i
  rw [push_succ]
  exact ha j

/-- Tarski–Vaught, with witnesses selected in X but evaluated in A. -/
theorem tarskiVaught (M : Structure.{u}) (r : M.Domain → M.Domain → Prop)
    (A X : M.Domain) (sub : Sub M X A) :
    Elem M r A X ↔ ∀ {n : Nat} (φ : Form (n + 1)) (a : Fin n → M.Domain),
      (∀ i, M.mem (a i) X) →
      (∃ x, M.mem x A ∧ Sat M r A φ (push x a)) →
      ∃ x, M.mem x X ∧ Sat M r A φ (push x a) := by
  constructor
  · intro h n φ a ha hex
    have hs := (h.2 (.ex φ) a ha).mpr (by rw [Sat]; exact hex)
    rw [Sat] at hs
    obtain ⟨x, hx, hs⟩ := hs
    exact ⟨x, hx, (h.2 φ _ (push_mem hx ha)).mp hs⟩
  · intro tv
    refine ⟨sub, ?_⟩
    intro n φ
    induction φ with
    | eq | mem | rel => intros; simp only [Sat]
    | neg φ ih =>
      intro a ha
      rw [Sat, Sat, ih a ha]
    | conj φ ψ ih jh =>
      intro a ha
      rw [Sat, Sat, ih a ha, jh a ha]
    | ex φ ih =>
      intro a ha
      rw [Sat, Sat]
      constructor
      · rintro ⟨x, hx, hs⟩
        exact ⟨x, sub x hx, (ih _ (push_mem hx ha)).mp hs⟩
      · intro h
        obtain ⟨x, hx, hs⟩ := tv φ a ha h
        exact ⟨x, hx, (ih _ (push_mem hx ha)).mpr hs⟩

theorem Elem.trans (h : Elem M r A X) (k : Elem M r X Y) : Elem M r A Y :=
  ⟨k.1.trans h.1, fun φ a ha =>
    (k.2 φ a ha).trans (h.2 φ a (fun i => k.1 _ (ha i)))⟩

theorem Elem.between (hx : Elem M r A X) (hy : Elem M r A Y) (sub : Sub M X Y) :
    Elem M r Y X :=
  ⟨sub, fun φ a ha => (hx.2 φ a ha).trans (hy.2 φ a (fun i => sub _ (ha i))).symm⟩

/-- Relativize quantifiers to the set in variable d; f renames parameters. -/
def Form.relativize : {n m : Nat} → Form n → (Fin n → Fin m) → Fin m → Form m
  | _, _, .eq i j, f, _ => .eq (f i) (f j)
  | _, _, .mem i j, f, _ => .mem (f i) (f j)
  | _, _, .rel i j, f, _ => .rel (f i) (f j)
  | _, _, .neg φ, f, d => .neg (φ.relativize f d)
  | _, _, .conj φ ψ, f, d => .conj (φ.relativize f d) (ψ.relativize f d)
  | _, _, .ex φ, f, d => .ex (.conj (.mem 0 d.succ)
      (φ.relativize (push 0 (fun i => (f i).succ)) d.succ))

/-- Semantic correctness even when the ambient carrier is a small model:
T is its trace on D, which need not be transitive. -/
theorem sat_relativize (r : M.Domain → M.Domain → Prop)
    (trace : Trace M X D T) (φ : Form n) (f : Fin n → Fin m) (d : Fin m)
    (a : Fin n → M.Domain) (b : Fin m → M.Domain) (hf : ∀ i, b (f i) = a i)
    (hd : b d = D) : Sat M r X (φ.relativize f d) b ↔ Sat M r T φ a := by
  induction φ generalizing m with
  | eq | mem | rel => simp only [Form.relativize, Sat, hf]
  | neg φ ih =>
    simp only [Form.relativize, Sat, ih f d a b hf hd]
  | conj φ ψ ih jh =>
    simp only [Form.relativize, Sat, ih f d a b hf hd, jh f d a b hf hd]
  | ex φ ih =>
    simp only [Form.relativize, Sat, push_zero, push_succ, hd]
    apply exists_congr
    intro x
    have ihx := ih (push 0 (fun i => (f i).succ)) d.succ (push x a) (push x b)
      (by
        intro i
        refine Fin.cases rfl (fun j => ?_) i
        simp only [push_succ, hf])
      (by rw [push_succ, hd])
    rw [ihx, trace x, and_assoc]

/-- The elementary part of Lemma 2.6. The smaller algebra's carrier D is
named in X; no closure of X under arbitrary intersections is assumed. -/
theorem Elem.trace (hx : Elem M r A X) (sub : Sub M D A) (hd : M.mem D X)
    (t : Trace M X D T) : Elem M r D T := by
  refine ⟨t.right, ?_⟩
  intro n φ a ha
  have td : Trace M A D D := fun x => ⟨fun h => ⟨sub x h, h⟩, And.right⟩
  have hb := push_mem hd (fun i => t.left _ (ha i))
  have hs := hx.2 (φ.relativize Fin.succ 0) (push D a) hb
  exact (sat_relativize r t φ Fin.succ 0 a (push D a) (push_succ D a) rfl).symm.trans
    (hs.trans (sat_relativize r td φ Fin.succ 0 a (push D a) (push_succ D a) rfl))

end UltimateL.Prelim
