import UltimateL_WoodinGHFiniteBasis

/-! A single coherent real-coded selector pays for every finite row.
The witness for the selector is kept *outside* all real quantifiers:
no choice of set-of-reals witnesses indexed by reals is used. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Relative Internal Pmax
variable {M : Structure.{0}}

noncomputable def gh_rt_decode_m {k} (read : Rt_form_m (k+1)) :
    {n m : Nat} → Rt_form_m n → (Fin n → Fin m) → (Fin k → Fin m) → Rt_form_m m
  | _, _, .falsum, _, _ => .falsum
  | _, _, .equal i j, a, _ => .equal (a i) (a j)
  | _, _, .member i j, a, _ => .member (a i) (a j)
  | _, _, .holds i, a, p => kc_rt_rename_m read (Fin.cases (a i) p)
  | _, _, .bounded φ cl d, a, _ => kc_rt_rename_m (.bounded φ cl d) a
  | _, _, .neg φ, a, p => .neg (gh_rt_decode_m read φ a p)
  | _, _, .conj φ ψ, a, p => .conj (gh_rt_decode_m read φ a p) (gh_rt_decode_m read ψ a p)
  | _, _, .existsR φ, a, p => .existsR (gh_rt_decode_m read φ
      (Fin.cases 0 (Fin.succ ∘ a)) (Fin.succ ∘ p))
  | _, _, .forallR φ, a, p => .forallR (gh_rt_decode_m read φ
      (Fin.cases 0 (Fin.succ ∘ a)) (Fin.succ ∘ p))

/-- The replacement is syntax-directed and exact through arbitrary
alternations of real quantifiers. Its decoder can use the very same
certificate predicate `D` throughout. -/
theorem gh_rt_decode_truth {k n m} {D E R : M.Domain} (read : Rt_form_m (k+1))
    (q : Rt_form_m n) (a : Fin n → Fin m) (p : Fin k → Fin m) (s : Fin m → M.Domain)
    (h : ∀ r, M.mem r R → (M.mem r E ↔ Rt_truth_d D R read (Fin.cases r (s ∘ p))))
    (ar : ∀ i, M.mem (s (a i)) R) :
    Rt_truth_d D R (gh_rt_decode_m read q a p) s ↔ Rt_truth_d E R q (s ∘ a) := by
  induction q generalizing m with
  | falsum => rfl
  | equal _ _ => rfl
  | member _ _ => rfl
  | holds i =>
    have slots : s ∘ Fin.cases (a i) p = Fin.cases (s (a i)) (s ∘ p) :=
      funext (Fin.cases rfl (fun _ => rfl))
    exact (kc_rt_rename_truth_l read _ D R s).trans ((Iff.of_eq
      (congrArg (Rt_truth_d D R read) slots)).trans (h _ (ar i)).symm)
  | bounded φ cl d =>
    exact (kc_rt_rename_truth_l (.bounded φ cl d) a D R s).trans (Formula.closed_env_l φ cl rfl)
  | neg q ih => exact not_congr (ih a p s h ar)
  | conj q₁ q₂ ih₁ ih₂ => exact and_congr (ih₁ a p s h ar) (ih₂ a p s h ar)
  | @existsR n q ih =>
    change (∃ r, M.mem r R ∧ _) ↔ (∃ r, M.mem r R ∧ _)
    refine exists_congr fun r => and_congr_right fun rr => ?_
    have ea : Fin.cases r s ∘ Fin.cases 0 (Fin.succ ∘ a) = Fin.cases r (s ∘ a) :=
      funext (Fin.cases rfl (fun _ => rfl))
    have ep : Fin.cases r s ∘ (Fin.succ ∘ p) = s ∘ p := funext fun _ => rfl
    exact (ih (Fin.cases 0 (Fin.succ ∘ a)) (Fin.succ ∘ p) (Fin.cases r s)
      (ep.symm ▸ h) (Fin.cases rr ar)).trans
      (Iff.of_eq (congrArg (Rt_truth_d E R q) ea))
  | @forallR n q ih =>
    change (∀ r, M.mem r R → _) ↔ (∀ r, M.mem r R → _)
    refine forall_congr' fun r => forall_congr' fun rr => ?_
    have ea : Fin.cases r s ∘ Fin.cases 0 (Fin.succ ∘ a) = Fin.cases r (s ∘ a) :=
      funext (Fin.cases rfl (fun _ => rfl))
    have ep : Fin.cases r s ∘ (Fin.succ ∘ p) = s ∘ p := funext fun _ => rfl
    exact (ih (Fin.cases 0 (Fin.succ ∘ a)) (Fin.succ ∘ p) (Fin.cases r s)
      (ep.symm ▸ h) (Fin.cases rr ar)).trans
      (Iff.of_eq (congrArg (Rt_truth_d E R q) ea))

private def ghInitialSlots {k} : {n : Nat} → Fin k → Fin (k+n)
  | 0, i => i
  | _+1, i => (ghInitialSlots i).succ

private def ghOtherSlots {k} : {n : Nat} → Fin n → Fin (k+n)
  | 0, i => i.elim0
  | _+1, i => Fin.cases 0 (fun j => (ghOtherSlots j).succ) i

private theorem gh_initial_read {k n} {v : Fin k → M.Domain} {u : Fin n → M.Domain}
    (i : Fin k) : ghPrepend v u (ghInitialSlots i) = v i := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih (u := fun j => u j.succ)

private theorem gh_other_read {k n} {v : Fin k → M.Domain} {u : Fin n → M.Domain}
    (i : Fin n) : ghPrepend v u (ghOtherSlots i) = u i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    exact Fin.cases rfl (fun j => ih (u := fun j => u j.succ) j) i

/-- A real pin whose every certificate reads the same actual set (it
may read it using the certificate itself) gives a positive definition
for every projective-in-the-set relation, with the same parameters.
In particular, apply to `holds` and `neg holds` for both signs. -/
theorem gh_rows_of_coherent_pin {k} {R E b : M.Domain} (v : Fin k → M.Domain)
    (pin : Rt_form_m (k+1)) (read : Rt_form_m (k+2))
    (br : M.mem b R)
    (existsPin : ∃ D, M.MemberSubset D R ∧ Rt_truth_d D R pin (Fin.cases b v))
    (uniform : ∀ D d, M.MemberSubset D R → M.mem d R →
      Rt_truth_d D R pin (Fin.cases d v) → ∀ r, M.mem r R →
      (M.mem r E ↔ Rt_truth_d D R read (Fin.cases r (Fin.cases d v)))) :
    ∀ qs, GhSigmaRows R E v qs := by
  intro qs n q _
  let j : Fin k → Fin (k+n+2) := fun i => (ghInitialSlots (n := n) i).succ.succ
  let p : Fin (k+1) → Fin (k+n+2) := Fin.cases 0 j
  let a : Fin (n+1) → Fin (k+n+2) := Fin.cases 1
    (fun i => (ghOtherSlots (k := k) i).succ.succ)
  refine ⟨.existsR (.conj (kc_rt_rename_m pin p) (gh_rt_decode_m read q a p)),?_⟩
  intro u ur y yr
  let s (d : M.Domain) : Fin (k+n+2) → M.Domain := Fin.cases d (Fin.cases y (ghPrepend v u))
  have pa d : s d ∘ p = Fin.cases d v :=
    funext (Fin.cases rfl (fun i => gh_initial_read i))
  have qa d : s d ∘ a = Fin.cases y u :=
    funext (Fin.cases rfl (fun i => gh_other_read i))
  have qr d : ∀ i, M.mem (s d (a i)) R := by
    change ∀ i, M.mem ((s d ∘ a) i) R
    rw [qa d]
    exact Fin.cases yr ur
  have pn D d : Rt_truth_d D R (kc_rt_rename_m pin p) (s d) ↔
      Rt_truth_d D R pin (Fin.cases d v) :=
    (kc_rt_rename_truth_l pin p D R (s d)).trans (Iff.of_eq (congrArg (Rt_truth_d D R pin) (pa d)))
  have tr D d (Ds : M.MemberSubset D R) (dr : M.mem d R) (yes : Rt_truth_d D R pin (Fin.cases d v)) :
      Rt_truth_d D R (gh_rt_decode_m read q a p) (s d) ↔ Rt_truth_d E R q (Fin.cases y u) :=
    (gh_rt_decode_truth read q a p (s d)
      (fun r rr => (uniform D d Ds dr yes r rr).trans (Iff.of_eq
        (congrArg (Rt_truth_d D R read) (congrArg (fun t : Fin (k+1) → M.Domain => (Fin.cases r t : Fin (k+2) → M.Domain)) (pa d).symm)))) (qr d)).trans
      (Iff.of_eq (congrArg (Rt_truth_d E R q) (qa d)))
  constructor
  · intro hit
    obtain ⟨D,Ds,yes⟩ := existsPin
    exact ⟨D,Ds,b,br,(pn D b).mpr yes,(tr D b Ds br yes).mpr hit⟩
  · rintro ⟨D,Ds,d,dr,yes,hit⟩
    exact (tr D d Ds dr ((pn D d).mp yes)).mp hit

/-- In particular, pointwise formulas for both signs and all prescribed
finite queries are generated by the very same coherent selector.
This requires neither a scale hypothesis nor real-indexed collection. -/
theorem gh_low_rows_of_coherent_pin {R E b x f g : M.Domain}
    (pin : Rt_form_m 4) (read : Rt_form_m 5) (br : M.mem b R)
    (existsPin : ∃ D, M.MemberSubset D R ∧ Rt_truth_d D R pin (fun i => [b,x,f,g].get i))
    (uniform : ∀ D d, M.MemberSubset D R → M.mem d R →
      Rt_truth_d D R pin (fun i => [d,x,f,g].get i) → ∀ r, M.mem r R →
      (M.mem r E ↔ Rt_truth_d D R read (fun i => [r,d,x,f,g].get i))) :
    GhDelta21 R x f g E ∧ ∀ qs, GhSigmaRows R E (fun i => [x,f,g].get i) qs := by
  let v : Fin 3 → M.Domain := fun i => [x,f,g].get i
  have pv (d : M.Domain) : Fin.cases d v = fun i => [d,x,f,g].get i :=
    funext (Fin.cases rfl (fun _ => rfl))
  have rv (r d : M.Domain) : Fin.cases r (Fin.cases d v) = fun i => [r,d,x,f,g].get i :=
    funext (Fin.cases rfl (Fin.cases rfl (fun _ => rfl)))
  have rows := gh_rows_of_coherent_pin v pin read br ((pv b).symm ▸ existsPin)
    (fun D d Ds dr h r rr => (rv r d).symm ▸ uniform D d Ds dr (pv d ▸ h) r rr)
  have sign (p : Rt_form_m 1) :
      GhSigma21 (M := M) R x f g (fun r => Rt_truth_d E R p (fun _ => r)) := by
    obtain ⟨θ,rs⟩ := rows [⟨0,p⟩] p (List.mem_cons_self ..)
    refine ⟨θ,fun r rr => ?_⟩
    have z := rs (fun i : Fin 0 => i.elim0) (fun i => i.elim0) r rr
    have eq : ∀ j : Fin 1, (Fin.cases r (fun i : Fin 0 => i.elim0) : Fin 1 → M.Domain) j = r :=
      Fin.cases rfl (fun i => i.elim0)
    rw [show (Fin.cases r (fun i : Fin 0 => i.elim0) : Fin 1 → M.Domain) = fun _ => r from funext eq] at z
    exact z.trans (exists_congr fun D => and_congr Iff.rfl (Iff.of_eq
      (congrArg (Rt_truth_d D R θ) (pv r))))
  exact ⟨⟨sign (.holds 0),sign (.neg (.holds 0))⟩,rows⟩

#print axioms gh_rt_decode_truth
#print axioms gh_rows_of_coherent_pin
#print axioms gh_low_rows_of_coherent_pin
end UltimateL.Intro.RankMarker
