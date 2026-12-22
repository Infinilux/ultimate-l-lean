import UltimateL_CaptureNative
import UltimateL_PrelimStandard

/-!
# Parameter-definable relations in the expanded algebras

`Presented` permits arbitrary renaming of the variable and parameter
slots, avoiding any appeals to countability or definability of a truth
predicate within the expanded algebra itself.
-/

namespace UltimateL.CaptureModel
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Stationary
open UltimateL.Prelim

universe u
variable {M : Structure.{u}} {r : M.Domain → M.Domain → Prop}
    {n m k : Nat} {A X Y U x y z ω κ W R G B T D : M.Domain}

def liftVar (f : Fin n → Fin m) : Fin (n+1) → Fin (m+1) := push 0 (fun i => (f i).succ)

def renameF : {n m : Nat} → Form n → (Fin n → Fin m) → Form m
  | _, _, .eq i j, f => .eq (f i) (f j)
  | _, _, .mem i j, f => .mem (f i) (f j)
  | _, _, .rel i j, f => .rel (f i) (f j)
  | _, _, .neg φ, f => .neg (renameF φ f)
  | _, _, .conj φ ψ, f => .conj (renameF φ f) (renameF ψ f)
  | _, _, .ex φ, f => .ex (renameF φ (liftVar f))

theorem renameSat (φ : Form n) (f : Fin n → Fin m) (v : Fin m → M.Domain) :
    Sat M r A (renameF φ f) v ↔ Sat M r A φ (fun i => v (f i)) := by
  induction φ generalizing m with
  | eq | mem | rel => simp only [renameF, Sat]
  | neg _ ih => exact not_congr (ih _ _)
  | conj _ _ ih jh => exact and_congr (ih _ _) (jh _ _)
  | ex φ ih =>
    rw [renameF, Sat, Sat]
    apply exists_congr
    intro z
    apply and_congr Iff.rfl
    rw [ih]
    have h : (fun i => push z v (liftVar f i)) = push z (fun i => v (f i)) := by
      funext i
      refine Fin.cases rfl (fun j => ?_) i
      simp only [liftVar, push_succ]
    rw [h]

def Presented (M : Structure.{u}) (r : M.Domain → M.Domain → Prop) (A X : M.Domain)
    {n : Nat} (P : (Fin n → M.Domain) → Prop) : Prop :=
  ∃ k, ∃ a : Fin k → M.Domain, (∀ i, M.mem (a i) X) ∧
    ∀ m (σ : Fin n → Fin m) (τ : Fin k → Fin m), ∃ φ : Form m,
      ∀ v, (∀ i, v (τ i) = a i) → (Sat M r A φ v ↔ P (fun i => v (σ i)))

namespace Presented
variable {P Q : (Fin n → M.Domain) → Prop}

theorem ofSat (φ : Form n) :
    Presented M r A X (fun v => Sat M r A φ v) :=
  ⟨0,fun i => i.elim0,fun i => i.elim0,fun _ σ _ => ⟨renameF φ σ, fun v _ => renameSat φ σ v⟩⟩

theorem congr (h : Presented M r A X P) (eq : ∀ v, P v ↔ Q v) :
    Presented M r A X Q := by
  obtain ⟨k,a,ha,c⟩ := h
  refine ⟨k,a,ha,fun m σ τ => ?_⟩
  obtain ⟨φ,e⟩ := c m σ τ
  exact ⟨φ,fun v h => (e v h).trans (eq _)⟩

theorem reindex (h : Presented M r A X P) (f : Fin n → Fin m) :
    Presented M r A X (fun v => P (fun i => v (f i))) := by
  obtain ⟨k,a,ha,c⟩ := h
  exact ⟨k,a,ha,fun l σ τ => c l (fun i => σ (f i)) τ⟩

theorem neg (h : Presented M r A X P) :
    Presented M r A X (fun v => ¬ P v) := by
  obtain ⟨k,a,ha,c⟩ := h
  refine ⟨k,a,ha,fun m σ τ => ?_⟩
  obtain ⟨φ,e⟩ := c m σ τ
  exact ⟨.neg φ, fun v h => not_congr (e v h)⟩

theorem conj (h : Presented M r A X P) (h' : Presented M r A X Q) :
    Presented M r A X (fun v => P v ∧ Q v) := by
  obtain ⟨k,a,ha,c⟩ := h
  obtain ⟨l,b,hb,d⟩ := h'
  let ab : Fin (k+l) → M.Domain := Fin.addCases a b
  refine ⟨k+l,ab,?_,fun m σ τ => ?_⟩
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [show ab _ = a j from Fin.addCases_left j]; exact ha _
    · rw [show ab _ = b j from Fin.addCases_right j]; exact hb _
  · obtain ⟨φ,e⟩ := c m σ (fun i => τ (Fin.castAdd l i))
    obtain ⟨ψ,e'⟩ := d m σ (fun i => τ (Fin.natAdd k i))
    refine ⟨.conj φ ψ,fun v h => and_congr (e v ?_) (e' v ?_)⟩
    · exact fun i => (h _).trans (Fin.addCases_left i)
    · exact fun i => (h _).trans (Fin.addCases_right i)

theorem ex {P : (Fin (n+1) → M.Domain) → Prop} (h : Presented M r A X P) :
    Presented M r A X (fun v => ∃ x, M.mem x A ∧ P (push x v)) := by
  obtain ⟨k,a,ha,c⟩ := h
  refine ⟨k,a,ha,fun m σ τ => ?_⟩
  obtain ⟨φ,e⟩ := c (m+1) (liftVar σ) (fun i => (τ i).succ)
  refine ⟨.ex φ,fun v h => ?_⟩
  rw [Sat]
  apply exists_congr
  intro z
  apply and_congr Iff.rfl
  have hh : ∀ i, push z v (τ i).succ = a i := fun i => (push_succ _ _ _).trans (h i)
  rw [e _ hh]
  have hx : (fun i => push z v (liftVar σ i)) = push z (fun i => v (σ i)) := by
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    simp only [liftVar, push_succ]
  rw [hx]

theorem specialize {P : (Fin (n+1) → M.Domain) → Prop}
    (h : Presented M r A X P) (hx : M.mem x X) :
    Presented M r A X (fun v => P (push x v)) := by
  obtain ⟨k,a,ha,c⟩ := h
  refine ⟨k+1,push x a,push_mem hx ha,fun m σ τ => ?_⟩
  obtain ⟨φ,e⟩ := c m (push (τ 0) σ) (fun i => τ i.succ)
  refine ⟨φ,fun v h => ?_⟩
  rw [e v (fun i => (h i.succ).trans (push_succ x a i))]
  have hv : (fun i => v (push (τ 0) σ i)) = push x (fun i => v (σ i)) := by
    funext i
    refine Fin.cases (h 0) (fun j => ?_) i
    simp only [push_succ]
  rw [hv]

theorem unique_value {P : (Fin 1 → M.Domain) → Prop}
    (h : Presented M r A X P) (ha : M.mem x A)
    (px : P (fun _ => x)) (unique : ∀ y, M.mem y A → P (fun _ => y) → y = x) :
    definableIn M r A X x := by
  obtain ⟨k,a,hx,c⟩ := h
  obtain ⟨φ,e⟩ := c (k+1) (fun _ => 0) Fin.succ
  exact ⟨k,φ,a,hx,ha,(e _ (push_succ x a)).mpr px,
    fun y hya hy => unique _ hya ((e _ (push_succ y a)).mp hy)⟩

theorem withParams (φ : Form (n+k)) (a : Fin k → M.Domain) (ha : ∀ i, M.mem (a i) X) :
    Presented M r A X (fun v : Fin n → M.Domain =>
      Sat M r A φ (Fin.addCases (motive := fun _ => M.Domain) v a)) := by
  refine ⟨k,a,ha,fun m σ τ => ⟨renameF φ (Fin.addCases σ τ),fun v h => ?_⟩⟩
  rw [renameSat]
  apply iff_of_eq
  apply congrArg (Sat M r A φ)
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.addCases_left, Fin.addCases_left]
  · rw [Fin.addCases_right, Fin.addCases_right]; exact h _

theorem fixedParams (φ : Form (k+1)) (a : Fin k → M.Domain) (ha : ∀ i, M.mem (a i) X) :
    Presented M r A X (fun v : Fin 1 → M.Domain => Sat M r A φ (push (v 0) a)) := by
  refine ⟨k,a,ha,fun m σ τ => ⟨renameF φ (push (σ 0) τ),fun v h => ?_⟩⟩
  rw [renameSat]
  apply iff_of_eq
  apply congrArg (Sat M r A φ)
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  simp only [push_succ]
  exact h _

theorem dclValue (h : definableIn M r A X x) :
    ∃ P : (Fin 1 → M.Domain) → Prop, Presented M r A X P ∧ M.mem x A ∧
      P (fun _ => x) ∧ ∀ y, M.mem y A → P (fun _ => y) → y = x := by
  obtain ⟨k,φ,a,hx,ha,pp,uniq⟩ := h
  exact ⟨_,fixedParams φ a hx,ha,pp,uniq⟩

theorem substDcl {P : (Fin (n+1) → M.Domain) → Prop}
    (h : Presented M r A X P) (hx : definableIn M r A X x) :
    Presented M r A X (fun v => P (push x v)) := by
  obtain ⟨Q,q,xa,px,uniq⟩ := dclValue hx
  apply ((h.conj (q.reindex (fun _ => 0))).ex).congr
  intro v
  constructor
  · rintro ⟨y,ya,hy,py⟩
    have eq := uniq _ ya py
    exact eq ▸ hy
  · exact fun hv => ⟨x,xa,hv,px⟩

/-- Substituting any finite block of definable parameters yields a
relation presented over the original base; the intermediate formulas
need not have a common number of parameters. -/
theorem substBlock (a : Fin k → M.Domain) (ha : ∀ i, definableIn M r A X (a i))
    {P : (Fin (n+k) → M.Domain) → Prop} (h : Presented M r A X P) :
    Presented M r A X (fun v : Fin n → M.Domain =>
      P (Fin.addCases (motive := fun _ => M.Domain) v a)) := by
  induction k with
  | zero =>
    apply h.congr
    intro v
    apply iff_of_eq
    apply congrArg P
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => j.elim0) i
    rw [Fin.addCases_left]; rfl
  | succ k ih =>
    let f : Fin (n+(k+1)) → Fin ((n+k)+1) := Fin.addCases
      (fun i => (Fin.castAdd k i).succ)
      (push 0 (fun i => (Fin.natAdd n i).succ))
    have t := (h.reindex f).substDcl (ha 0)
    apply (ih (fun i => a i.succ) (fun i => ha _) t).congr
    intro v
    apply iff_of_eq
    apply congrArg P
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [f, Fin.addCases_left, push_succ]
    · rw [Fin.addCases_right]
      refine Fin.cases ?_ (fun l => ?_) j
      · simp only [f, Fin.addCases_right, push_zero]
      · simp only [f, Fin.addCases_right, push_succ]

theorem overDcl {P : (Fin n → M.Domain) → Prop} (h : Presented M r A U P)
    (hu : ∀ x, M.mem x U → definableIn M r A X x) : Presented M r A X P := by
  obtain ⟨k,a,ha,c⟩ := h
  obtain ⟨φ,e⟩ := c (n+k) (Fin.castAdd k) (Fin.natAdd n)
  apply (substBlock a (fun i => hu _ (ha i)) (ofSat φ)).congr
  intro v
  rw [e _ (fun i => by rw [Fin.addCases_right])]
  simp only [Fin.addCases_left]

end Presented

theorem paramDcl (sub : Sub M X A) (hx : M.mem x X) : definableIn M r A X x :=
  ⟨1,.eq 0 1,fun _ => x,fun _ => hx,sub _ hx,by rw [Sat]; rfl,
    fun _ _ h => by rw [Sat] at h; exact h⟩

theorem dclTrans (h : definableIn M r A U x)
    (hu : ∀ z, M.mem z U → definableIn M r A X z) : definableIn M r A X x := by
  obtain ⟨_,q,xa,px,uniq⟩ := Presented.dclValue h
  exact (q.overDcl hu).unique_value xa px uniq

end UltimateL.CaptureModel
