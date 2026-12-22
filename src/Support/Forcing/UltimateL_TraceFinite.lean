import UltimateL_CollapseTrace
import YesMetaZFC.Model.SetTheory.Nonstandard.StandardCut

/-!
# Why finite tuples from a seed are in the range of the inverse collapse

The point `j''Z` need not be in the range of j. A finite sequence of its
elements, however, is in the range. We prove this for actual set-coded
graphs, under external accessibility of the target ω, not merely for
Lean tuples. This is the closure argument needed by Claim 2.15.2.
-/

namespace UltimateL.CollapseTrace

open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Stationary

universe u v
variable {M : Structure.{u}} {N : Structure.{v}} {j : M.Domain → N.Domain}
  (e : Pe_d (M := M) (N := N) j)
  (m : M.Models KP) (n : N.Models KP)

include e in
theorem omega_map {ω : M.Domain} (hw : M.IsOmega ω) : N.IsOmega (j ω) := by
  let ρ : Env M 1 := ⟨fun _ => ω, fun _ => ω⟩
  exact (Formula.satisfies_isOmega_iff (image_env_l j ρ) .newest).mp
    ((e (Formula.isOmega .newest) (by simp -implicitDefEqProofs) ρ).mp
      ((Formula.satisfies_isOmega_iff ρ .newest).mpr hw))

include e in
theorem numeral_map {x : M.Domain} {k : Nat} (h : Num_d (M := M) k x) :
    Num_d (M := N) k (j x) := by
  let ρ : Env M 1 := ⟨fun _ => x, fun _ => x⟩
  exact (num_sat_l k (image_env_l j ρ) .newest).mp
    ((e _ (num_closed_l k .newest rfl) ρ).mp ((num_sat_l k ρ .newest).mpr h))

include e m n in
theorem singleton_map {s x : M.Domain} (h : M.IsSingletonOf s x) :
    N.IsSingletonOf (j s) (j x) := by
  let ρ : Env M 2 := ⟨fun i => [s,x].get i, fun _ => x⟩
  exact (Formula.satisfies_isSingleton_iff n.1 (image_env_l j ρ) .newest (.bound 1)).mp
    ((e (Formula.isSingleton .newest (.bound 1)) (by simp -implicitDefEqProofs) ρ).mp
      ((Formula.satisfies_isSingleton_iff m.1 ρ .newest (.bound 1)).mpr h))

include e in
theorem join_map {z x y : M.Domain} (h : M.IsUnionOfTwo z x y) :
    N.IsUnionOfTwo (j z) (j x) (j y) := by
  let ρ : Env M 3 := ⟨fun i => [z,x,y].get i, fun _ => x⟩
  exact (Formula.satisfies_isUnionOfTwo_iff (image_env_l j ρ) .newest (.bound 1) (.bound 2)).mp
    ((e (Formula.isUnionOfTwo .newest (.bound 1) (.bound 2)) (by simp [Formula.isUnionOfTwo, Definitional.Formula.FreeClosed]) ρ).mp
      ((Formula.satisfies_isUnionOfTwo_iff ρ .newest (.bound 1) (.bound 2)).mpr h))

include e m n in
theorem code_map {p x y : M.Domain} (h : KPair_d M p x y) : KPair_d N (j p) (j x) (j y) := by
  let ρ : Env M 3 := ⟨fun i => [p,x,y].get i, fun _ => x⟩
  exact (kpair_sat_l N n.1 (image_env_l j ρ) .newest (.bound 1) (.bound 2)).mp
    ((e (kpair_m .newest (.bound 1) (.bound 2)) (by simp -implicitDefEqProofs) ρ).mp
      ((kpair_sat_l M m.1 ρ .newest (.bound 1) (.bound 2)).mpr h))

include e in
theorem edge_map {x y F : M.Domain} (h : M.PairMember (kp_pair_l m) x y F) :
    N.PairMember (kp_pair_l n) (j x) (j y) (j F) := by
  obtain ⟨p, hp, hf⟩ := h
  exact ⟨j p, code_map e m n hp, (mem_iff e p F).mp hf⟩

include e m n in
theorem finite_range {k : Nat} (f : Fin k → M.Domain) :
    ∃ u, ∀ x, N.mem x (j u) ↔ ∃ i, j (f i) = x := by
  induction k with
  | zero =>
    obtain ⟨o, ho⟩ := KP.exists_empty m
    have empty := numeral_map e (x := o) (k := 0) ho
    exact ⟨o, fun x => ⟨fun h => (empty x h).elim, fun ⟨i, _⟩ => Fin.elim0 i⟩⟩
  | succ k ih =>
    obtain ⟨v, hv⟩ := ih (fun i => f i.succ)
    obtain ⟨s, hs⟩ := KP.exists_singleton m (f 0)
    obtain ⟨u, hu⟩ := KP.exists_unionOfTwo m s v
    have singleton := singleton_map e m n (s := s) (x := f 0) hs
    refine ⟨u, fun x => (join_map e hu x).trans ?_⟩
    rw [singleton x, hv x]
    constructor
    · rintro (h | ⟨i, h⟩)
      · exact ⟨0, h.symm⟩
      · exact ⟨i.succ, h⟩
    · rintro ⟨i, hi⟩
      revert hi
      exact Fin.cases (fun h => Or.inl h.symm) (fun b h => Or.inr ⟨b, h⟩) i

/- Finite graph lifting. Nothing requires t itself to be in ran j. -/
include e m in
theorem pull_sequence {k : Nat} {d t s : N.Domain}
    (hd : Num_d (M := N) k d)
    (f : N.IsSetFunctionFromTo (kp_pair_l n) s d t)
    (within : ∀ y, N.mem y t → ∃ x, j x = y) : ∃ u, j u = s := by
  have pick (i : Fin k) : ∃ p : M.Domain,
      N.mem (j p) s ∧ ∃ a b, Num_d (M := N) i.val a ∧ KPair_d N (j p) a b := by
    obtain ⟨a, ha⟩ := num_exists_l m i.val
    have hj := numeral_map e ha
    have hja := (num_members_l n.1 hd).mpr ⟨i, hj⟩
    obtain ⟨b, hb, pair, hpair, hs⟩ := f.2.2 (j a) hja
    obtain ⟨z, rfl⟩ := within b hb
    obtain ⟨p, hp⟩ := (kp_pair_l m).total a z
    have hcode := code_map e m n hp
    have heq : j p = pair := (kp_pair_l n).unique hcode hpair
    exact ⟨p, heq.symm ▸ hs, j a, j z, hj, hcode⟩
  let p := fun i => Classical.choose (pick i)
  have ps (i : Fin k) : N.mem (j (p i)) s ∧
      ∃ a b, Num_d (M := N) i.val a ∧ KPair_d N (j (p i)) a b :=
    Classical.choose_spec (pick i)
  obtain ⟨u, hu⟩ := finite_range e m n p
  refine ⟨u, n.1.eq_of_same_members _ _ (fun x => (hu x).trans ?_)⟩
  constructor
  · rintro ⟨i, rfl⟩
    exact (ps i).1
  · intro hx
    obtain ⟨a, b, hc⟩ := f.1.1 x hx
    have edge : N.PairMember (kp_pair_l n) a b s := ⟨x, hc, hx⟩
    obtain ⟨i, hi⟩ := (num_members_l n.1 hd).mp (f.input_mem_of_pairMember edge)
    obtain ⟨hs, a', b', ha', hp'⟩ := ps i
    have ea := num_unique_l n.1 ha' hi
    subst a'
    have eb := f.1.2 a b' b ⟨j (p i), hp', hs⟩ edge
    subst b'
    exact ⟨i, (kp_pair_l n).unique hp' hc⟩

/- Every point with extension j''Z is closed under the *image* of
any ground-model function F : Z^{<ω} → Z. -/
include e in
theorem image_closed {ω Z S F : M.Domain} {t : N.Domain}
    (hw : M.IsOmega ω) (std : Acc N.mem (j ω))
    (fn : M.IsSetFunctionFromTo (kp_pair_l m) F S Z)
    (ht : ∀ x, N.mem x t ↔ image M N j Z x) :
    Fs_closed_d (kp_pair_l n) (j ω) (j F) t := by
  intro d s x hd hs sx
  obtain ⟨k, hk⟩ := (std_omega_acc_iff_l n (omega_map e hw)).mp std d hd
  obtain ⟨r, rfl⟩ := pull_sequence e m n hk hs (fun y hy => by
    obtain ⟨z, _, hz⟩ := (ht y).mp hy
    exact ⟨z, hz⟩)
  let ρ : Env M 3 := ⟨fun i => [F,S,Z].get i, fun _ => F⟩
  have mapped : N.IsSetFunctionFromTo (kp_pair_l n) (j F) (j S) (j Z) :=
    (Formula.satisfies_isFunctionFromTo_iff (kp_pair_l n) n.1 (image_env_l j ρ)
      .newest (.bound 1) (.bound 2)).mp
    ((e (Formula.isFunctionFromTo kpair_convention_l .newest (.bound 1) (.bound 2))
      (by simp -implicitDefEqProofs) ρ).mp
      ((Formula.satisfies_isFunctionFromTo_iff (kp_pair_l m) m.1 ρ .newest
        (.bound 1) (.bound 2)).mpr fn))
  obtain ⟨y, hy, ry⟩ := fn.2.2 r ((mem_iff e r S).mpr (mapped.input_mem_of_pairMember sx))
  exact (ht x).mpr ⟨y, hy, mapped.1.2 (j r) (j y) x (edge_map e m n ry) sx⟩

end UltimateL.CollapseTrace
