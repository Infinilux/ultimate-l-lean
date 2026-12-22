import UltimateL_MatchComparison
import YesMetaZFC.Logic.FirstOrder.NatPairing

/-! # Building an actual generic collapse from finite extension tests

States store one condition and a **finite** list of name/object pairs.
Every demand concerns either a single dense set or one membership edge.
No generic filter occurs in the definition of a system.
-/
namespace UltimateL.Sealing.FiniteComparison
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.Model.SmallGraph
open YesMetaZFC.Logic.FirstOrder.NatPairing
universe u v
variable {M : Structure.{u}} {D : Structure.{v}} {P U : M.Domain}

/-- The second component of a state is a literal finite list, not an
enumeration of a complete generic or a total valuation function. -/
abbrev State (M : Structure.{u}) (D : Structure.{v}) :=
  M.Domain × List (M.Domain × D.Domain)

def Refines (P U : M.Domain) (s t : State M D) : Prop :=
  Below_d M P U P t.1 s.1 ∧ ∀ a, a ∈ s.2 → a ∈ t.2

/-- Local requirements. The backward requirement only concerns an entry
already accepted below the current condition. Its future activation is
handled by the fair schedule in the realization proof. -/
structure System (P U : M.Domain) (good : State M D → Prop) : Prop where
  proper : ∀ s, good s → M.mem s.1 P ∧ s.1 ≠ P
  typed : ∀ s, good s → ∀ τ A, (τ,A) ∈ s.2 → Name_d M P τ
  dense : ∀ s, good s → ∀ E, Dense_d M P U P (fun p => M.mem p E) s.1 →
    ∃ t, good t ∧ Refines P U s t ∧ M.mem t.1 E
  forth : ∀ s, good s → ∀ τ A, (τ,A) ∈ s.2 → ∀ B, D.mem B A →
    ∃ t, good t ∧ Refines P U s t ∧ ∃ σ r, Entry_d M σ r τ ∧ Entry_d M t.1 r U ∧ (σ,B) ∈ t.2
  back : ∀ s, good s → ∀ τ A, (τ,A) ∈ s.2 → ∀ σ r,
    Entry_d M σ r τ → Entry_d M s.1 r U →
    ∃ t, good t ∧ Refines P U s t ∧ ∃ B, D.mem B A ∧ (σ,B) ∈ t.2

inductive Request (M : Structure.{u}) (D : Structure.{v}) where
  | dense (E : M.Domain)
  | forth (τ : M.Domain) (A B : D.Domain)
  | back (τ : M.Domain) (A : D.Domain) (σ r : M.Domain)

def Answers (P U : M.Domain) (s t : State M D) : Request M D → Prop
  | .dense E => Dense_d M P U P (fun p => M.mem p E) s.1 → M.mem t.1 E
  | .forth τ A B => (τ,A) ∈ s.2 → D.mem B A →
      ∃ σ r, Entry_d M σ r τ ∧ Entry_d M t.1 r U ∧ (σ,B) ∈ t.2
  | .back τ A σ r => (τ,A) ∈ s.2 → Entry_d M σ r τ → Entry_d M s.1 r U →
      ∃ B, D.mem B A ∧ (σ,B) ∈ t.2


theorem schedule (e : Nat → M.Domain) (onto : Function.Surjective e)
    (d : Nat → D.Domain) (allD : Function.Surjective d) :
    ∃ f : Nat → Request M D, ∀ R n, ∃ m, n ≤ m ∧ f m = R := by
  let q : Nat → Request M D := fun i =>
    if first i = 0 then .dense (e (second i))
    else if first i = 1 then .forth (e (first (second i)))
      (d (first (second (second i)))) (d (second (second (second i))))
    else .back (e (first (second i))) (d (first (second (second i))))
      (e (first (second (second (second i))))) (e (second (second (second (second i)))))
  have all : Function.Surjective q := by
    intro R
    cases R with
    | dense E =>
      obtain ⟨i,rfl⟩ := onto E
      exact ⟨pair 0 i, by simp [q]⟩
    | forth τ A B =>
      obtain ⟨i,rfl⟩ := onto τ
      obtain ⟨j,rfl⟩ := allD A
      obtain ⟨k,rfl⟩ := allD B
      exact ⟨pair 1 (pair i (pair j k)), by simp [q]⟩
    | back τ A σ r =>
      obtain ⟨i,rfl⟩ := onto τ
      obtain ⟨j,rfl⟩ := allD A
      obtain ⟨k,rfl⟩ := onto σ
      obtain ⟨l,rfl⟩ := onto r
      exact ⟨pair 2 (pair i (pair j (pair k l))), by simp [q]⟩
  refine ⟨fun m => q (first m),fun R n => ?_⟩
  obtain ⟨i,rfl⟩ := all R
  exact ⟨pair i n,le_pair_right i n,congrArg q (first_pair i n)⟩

variable {good : State M D → Prop} (ord : Cond_order_d M P U P) (sys : System P U good)

include ord sys in
theorem System.step {s : State M D} (hs : good s) (R : Request M D) :
    ∃ t, good t ∧ Refines P U s t ∧ Answers P U s t R := by
  have id : Refines P U s s :=
    ⟨below_refl_l ord (sys.proper s hs).1 (sys.proper s hs).2, fun _ h => h⟩
  cases R with
  | dense E =>
    by_cases h : Dense_d M P U P (fun p => M.mem p E) s.1
    · obtain ⟨t, ht, lt, mem⟩ := sys.dense s hs E h
      exact ⟨t,ht,lt,fun _ => mem⟩
    · exact ⟨s,hs,id,fun h' => False.elim (h h')⟩
  | forth τ A B =>
    by_cases h : (τ,A) ∈ s.2 ∧ D.mem B A
    · obtain ⟨t, ht, lt, e⟩ := sys.forth s hs τ A h.1 B h.2
      exact ⟨t,ht,lt,fun _ _ => e⟩
    · exact ⟨s,hs,id,fun a b => False.elim (h ⟨a,b⟩)⟩
  | back τ A σ r =>
    by_cases h : (τ,A) ∈ s.2 ∧ Entry_d M σ r τ ∧ Entry_d M s.1 r U
    · obtain ⟨t, ht, lt, e⟩ := sys.back s hs τ A h.1 σ r h.2.1 h.2.2
      exact ⟨t,ht,lt,fun _ _ _ => e⟩
    · exact ⟨s,hs,id,fun a b c => False.elim (h ⟨a,b,c⟩)⟩

structure Run (P U : M.Domain) (good : State M D → Prop) (x : Nat → State M D) : Prop where
  ok : ∀ n, good (x n)
  step : ∀ n, Refines P U (x n) (x (n+1))
  fair : ∀ R n, ∃ m, n ≤ m ∧ Answers P U (x m) (x (m+1)) R

include ord sys in
theorem System.run (e : Nat → M.Domain) (onto : Function.Surjective e)
    (d : Nat → D.Domain) (allD : Function.Surjective d)
    {s : State M D} (hs : good s) :
    ∃ x : Nat → State M D, x 0 = s ∧ Run P U good x := by
  obtain ⟨f,hf⟩ := schedule (M:=M) (D:=D) e onto d allD
  let next (n : Nat) (t : {t // good t}) : {t // good t} :=
    ⟨Classical.choose (sys.step ord t.2 (f n)), (Classical.choose_spec (sys.step ord t.2 (f n))).1⟩
  let chain : Nat → {t // good t} := Nat.rec (motive := fun _ => {t // good t}) ⟨s,hs⟩ next
  refine ⟨fun i => (chain i).1, rfl, fun i => (chain i).2, fun i =>
    (Classical.choose_spec (sys.step ord (chain i).2 (f i))).2.1, fun R n => ?_⟩
  obtain ⟨m, le, rfl⟩ := hf R n
  exact ⟨m,le,(Classical.choose_spec (sys.step ord (chain m).2 (f m))).2.2⟩

def accept (P U : M.Domain) (x : Nat → State M D) (p : M.Domain) : Prop :=
  M.mem p P ∧ ∃ n, Entry_d M (x n).1 p U

def record (x : Nat → State M D) (τ : M.Domain) (A : D.Domain) : Prop :=
  ∃ n, (τ,A) ∈ (x n).2

variable {x : Nat → State M D} (run : Run P U good x)
include sys run

theorem Run.proper (n : Nat) : M.mem (x n).1 P ∧ (x n).1 ≠ P :=
  sys.proper _ (run.ok n)

theorem Run.typed {τ : M.Domain} {A : D.Domain} (h : record x τ A) : Name_d M P τ := by
  obtain ⟨n,mem⟩ := h
  exact sys.typed _ (run.ok n) _ _ mem

include ord

theorem Run.later {n m : Nat} (le : n ≤ m) : Refines P U (x n) (x m) := by
  induction le with
  | refl =>
    exact ⟨below_refl_l ord (run.proper sys n).1 (run.proper sys n).2, fun _ h => h⟩
  | @step m _ ih =>
    exact ⟨below_trans_l ord (run.proper sys n).1 (run.step m).1 ih.1,
      fun a h => (run.step m).2 a (ih.2 a h)⟩

theorem Run.accepts (n : Nat) : accept P U x (x n).1 :=
  ⟨(run.proper sys n).1,n,ord.refl _ (run.proper sys n).1⟩

theorem Run.below {p : M.Domain} (hp : M.mem p P) {n m : Nat}
    (h : Entry_d M (x n).1 p U) (le : n ≤ m) : Below_d M P U P (x m).1 p :=
  below_trans_l ord hp (run.later ord sys le).1
    ⟨(run.proper sys n).1,(run.proper sys n).2,h⟩

theorem Run.generic : Generic_d M P U P (accept P U x) := by
  refine ⟨?_,⟨_,run.accepts ord sys 0⟩,?_,?_,?_⟩
  · rintro p ⟨hp,n,entry⟩
    refine ⟨hp,fun eq => (run.proper sys n).2 (ord.zero _ (run.proper sys n).1 ?_)⟩
    exact eq ▸ entry
  · rintro p q ⟨hp,n,e⟩ hq le
    exact ⟨hq,n,ord.trans _ _ _ (run.proper sys n).1 hp hq e le⟩
  · rintro p q ⟨hp,i,e⟩ ⟨hq,j,f⟩
    exact ⟨_,run.accepts ord sys (max i j),(run.below ord sys hp e (Nat.le_max_left i j)).2.2,
      (run.below ord sys hq f (Nat.le_max_right i j)).2.2⟩
  · rintro p ⟨hp,n,e⟩ E dense
    obtain ⟨m,le,ans⟩ := run.fair (.dense E) n
    exact ⟨_,run.accepts ord sys (m+1),ans (dense_lower_l ord _ p _ hp
      (run.below ord sys hp e le) dense)⟩

theorem Run.forth {τ : M.Domain} {A B : D.Domain} (h : record x τ A) (b : D.mem B A) :
    ∃ σ r, Entry_d M σ r τ ∧ accept P U x r ∧ record x σ B := by
  obtain ⟨n,t⟩ := h
  obtain ⟨m,le,ans⟩ := run.fair (.forth τ A B) n
  obtain ⟨σ,r,entry,below,added⟩ := ans ((run.later ord sys le).2 _ t) b
  exact ⟨σ,r,entry,⟨(name_entry_l M (sys.typed _ (run.ok n) _ _ t) entry).2,
    m+1,below⟩,m+1,added⟩

theorem Run.back {τ σ r : M.Domain} {A : D.Domain} (h : record x τ A)
    (entry : Entry_d M σ r τ) (acc : accept P U x r) :
    ∃ B, D.mem B A ∧ record x σ B := by
  obtain ⟨n,t⟩ := h
  obtain ⟨hr,i,e⟩ := acc
  obtain ⟨m,le,ans⟩ := run.fair (.back τ A σ r) (max n i)
  obtain ⟨B,b,added⟩ := ans ((run.later ord sys (Nat.le_trans (Nat.le_max_left n i) le)).2 _ t)
    entry (run.below ord sys hr e (Nat.le_trans (Nat.le_max_right n i) le)).2.2
  exact ⟨B,b,m+1,added⟩

end UltimateL.Sealing.FiniteComparison
