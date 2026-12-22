import UltimateL_CaptureDcl

/-!
# Coding finitely many new parameters by one Kuratowski pair term

When Y is nonempty and closed under ordered pairs, any relation
presented over X∪Y can be presented over X with one auxiliary argument
from Y. No enumeration or internal countability of Y is needed.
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


def PairClosed (M : Structure.{u}) (Y : M.Domain) : Prop :=
  ∀ x y, M.mem x Y → M.mem y Y → ∃ p, M.mem p Y ∧ KPair_d M p x y

theorem pairClosedTrace (Z : M.Models ZF) {δ : M.Domain}
    (rank : V_d (kp_pair_l (ZF.modelsKP Z)) δ R) (lim : M.IsLimitOrdinal δ)
    (tr : M.TransitiveSet B) (rb : Sub M R B) (e : Elem M r B Y)
    (t : Trace M Y R T) : PairClosed M T := by
  intro x y hx hy
  obtain ⟨p,hp⟩ := (kp_pair_l (ZF.modelsKP Z)).total x y
  have pr := ZF.v_kpair_mem_l Z lim rank (t.right _ hx) (t.right _ hy) hp
  let a := push x (fun _ : Fin 1 => y)
  have ay : ∀ i, M.mem (a i) Y := push_mem (t.left _ hx) (fun _ => t.left _ hy)
  have pb := rb _ pr
  obtain ⟨q,qy,hq⟩ := (tarskiVaught M r B Y e.1).mp e
    (.ordered 0 1 2) a ay ⟨p,pb,(sat_ordered tr (push p a) 0 1 2 pb).mpr hp⟩
  have eq : p = q := (kp_pair_l (ZF.modelsKP Z)).unique hp
    ((sat_ordered tr (push q a) 0 1 2 (e.1 _ qy)).mp hq)
  subst q
  exact ⟨p,(t _).mpr ⟨qy,pr⟩,hp⟩

def Packed (M : Structure.{u}) (r : M.Domain → M.Domain → Prop) (A X Y : M.Domain)
    {n : Nat} (P : (Fin n → M.Domain) → Prop) : Prop :=
  ∃ t, M.mem t Y ∧ ∃ Q : (Fin (n+1) → M.Domain) → Prop,
    Presented M r A X Q ∧ ∀ v, Q (push t v) ↔ P v

namespace Packed
variable {P Q : (Fin n → M.Domain) → Prop}

theorem congr (h : Packed M r A X Y P) (eq : ∀ v, P v ↔ Q v) :
    Packed M r A X Y Q := by
  obtain ⟨t,ty,H,pr,e⟩ := h
  exact ⟨t,ty,H,pr,fun v => (e v).trans (eq v)⟩

theorem simple (h : Presented M r A X P) (ne : ∃ t, M.mem t Y) :
    Packed M r A X Y P := by
  obtain ⟨t,ty⟩ := ne
  refine ⟨t,ty,_,h.reindex Fin.succ,fun v => ?_⟩
  simp only [push_succ]

theorem specialize (K : M.Models KP) (tr : M.TransitiveSet A)
    (ya : Sub M Y A) (pair : PairClosed M Y)
    {P : (Fin (n+1) → M.Domain) → Prop} (h : Packed M r A X Y P)
    (hx : M.mem x X ∨ M.mem x Y) : Packed M r A X Y (fun v => P (push x v)) := by
  obtain ⟨t,ty,Q,pr,e⟩ := h
  rcases hx with hx|hx
  · let f : Fin (n+2) → Fin (n+2) := push 1 (push 0 (fun i => i.succ.succ))
    refine ⟨t,ty,_,(pr.reindex f).specialize hx,fun v => ?_⟩
    have eq : (fun i => push x (push t v) (f i)) = push t (push x v) := by
      funext i
      refine Fin.cases rfl (fun j => ?_) i
      refine Fin.cases rfl (fun l => ?_) j
      simp only [f,push_succ]
    rw [eq,e]
  · obtain ⟨p,py,hp⟩ := pair t x ty hx
    let f : Fin (n+2) → Fin (n+3) := push 0 (push 1 (fun i => i.succ.succ.succ))
    have pq := ((pr.reindex f).conj (Presented.ofSat (.ordered 2 0 1))).ex.ex
    refine ⟨p,py,_,pq,fun v => ?_⟩
    refine Iff.trans ?_ (e (push x v))
    have eq : (fun i => push t (push x (push p v)) (f i)) = push t (push x v) := by
      funext i
      refine Fin.cases rfl (fun j => ?_) i
      refine Fin.cases rfl (fun l => ?_) j
      simp only [f,push_succ]
    constructor
    · rintro ⟨u,_,s,_,hQ,ordered⟩
      have hsu : KPair_d M p s u :=
        (sat_ordered tr (push s (push u (push p v))) 2 0 1 (ya _ py)).mp ordered
      obtain ⟨rfl,rfl⟩ := (kp_pair_l K).injective hp hsu
      exact eq ▸ hQ
    · intro hQ
      exact ⟨x,ya _ hx,t,ya _ ty,eq.symm ▸ hQ,
        (sat_ordered tr (push t (push x (push p v))) 2 0 1 (ya _ py)).mpr hp⟩

theorem block (K : M.Models KP) (tr : M.TransitiveSet A)
    (ya : Sub M Y A) (ne : ∃ t, M.mem t Y) (pair : PairClosed M Y)
    (a : Fin k → M.Domain) (ha : ∀ i, M.mem (a i) X ∨ M.mem (a i) Y)
    {P : (Fin (n+k) → M.Domain) → Prop} (h : Presented M r A X P) :
    Packed M r A X Y (fun v : Fin n → M.Domain =>
      P (Fin.addCases (motive := fun _ => M.Domain) v a)) := by
  induction k generalizing n with
  | zero =>
    apply (simple h ne).congr
    intro v
    apply iff_of_eq
    apply congrArg P
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => j.elim0) i
    rw [Fin.addCases_left]; rfl
  | succ k ih =>
    let f : Fin (n+(k+1)) → Fin ((n+1)+k) := Fin.addCases
      (fun i => Fin.castAdd k i.succ)
      (push (Fin.castAdd k 0) (fun i => Fin.natAdd (n+1) i))
    have t := ih (n := n+1) (fun i => a i.succ) (fun i => ha _) (h.reindex f)
    apply (specialize K tr ya pair t (ha 0)).congr
    intro v
    apply iff_of_eq
    apply congrArg P
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [f, Fin.addCases_left, push_succ]
    · rw [Fin.addCases_right]
      refine Fin.cases ?_ (fun l => ?_) j
      · simp only [f, Fin.addCases_left, Fin.addCases_right, push_zero]
      · simp only [f, Fin.addCases_right, push_succ]

theorem ofUnion (K : M.Models KP) (tr : M.TransitiveSet A)
    (ya : Sub M Y A) (ne : ∃ t, M.mem t Y) (pair : PairClosed M Y)
    (un : M.IsUnionOfTwo U X Y) (h : Presented M r A U P) :
    Packed M r A X Y P := by
  obtain ⟨k,a,ha,c⟩ := h
  obtain ⟨φ,e⟩ := c (n+k) (Fin.castAdd k) (Fin.natAdd n)
  apply (block K tr ya ne pair a (fun i => (un _).mp (ha i)) (Presented.ofSat φ)).congr
  intro v
  rw [e _ (fun i => by rw [Fin.addCases_right])]
  simp only [Fin.addCases_left]

end Packed
end UltimateL.CaptureModel
