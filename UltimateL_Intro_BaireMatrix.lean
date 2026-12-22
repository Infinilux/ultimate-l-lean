import UltimateL_Intro_Baire
import UltimateL_TowerSealing

/-!
# Poveda §3.4: a single Π₂ formula for the upper inclusion

A challenge set x can contain any triple X,T,f. A single response set y
bounds all the needed witnesses at once: either a subfamily S of T whose
union is not open, or a sequence of dense opens in T. Hence y can be
chosen by elementary powerset operations, without any choice principle.
This is a certificate for the *actual* fragment used in §2.1.
-/

namespace UltimateL.Intro
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Descriptive
open UltimateL.Maximality UltimateL.Sealing
universe u
variable {M : Structure.{u}}

/-- All quantifiers are bounded in this statement. -/
set_predicate Reply / reply_m (w R Γ x y) in M :=
  ⟪∀ A ∈ Γ, A ⊆ R ∧ ∀ X ∈ x, ∀ T ∈ x, ∀ f ∈ x, OpenFamily(X,T) →
    Continuous(w,R,X,T,f) → ∃ z ∈ y, ¬ UnionAt(X,T,z) ∨ BaireCertificate(w,R,A,X,T,f,z)⟫

theorem reply_delta {d} (w R Γ x y : Term d) : (reply_m w R Γ x y).IsDelta0 :=
  .forallMem _ <| .conj (.atom ..) <| .forallMem _ <| .forallMem _ <| .forallMem _ <|
    .imp (openFamily_delta ..) <| .imp (continuous_delta ..) <| .existsMem _ <|
    .disj (.neg (unionAt_delta ..)) (baireCertificate_delta ..)

/-- The input is b = (ω,(R,Γ)). The output set also supplies its components. -/
set_predicate Answer / answer_m (y x b) bound in M :=
  ⟪∃ w ∈ y, ∃ p ∈ y, ∃ R ∈ y, ∃ Γ ∈ y, kpair0_sat_l(b,w,p) ∧ kpair0_sat_l(p,R,Γ) ∧
    Reply(w,R,Γ,x,y)⟫

noncomputable def ubMatrix : Matrix where
  code := closedₛ[answer_m_freeClosed] answer_m
  delta0 := deltaₛ .existsMem _ <| .existsMem _ <| .existsMem _ <| .existsMem _ <|
    .conj (kpair0_delta_l ..) <| .conj (kpair0_delta_l ..) (reply_delta ..)

theorem ubMatrix_pi2 : (piCode ubMatrix).IsPi2 := piCode_pi2 _

theorem eval_ubMatrix (Z : M.Models ZF) (b x y : M.Domain) :
    MatrixSat M ubMatrix b x y ↔ Answer (M := M) y x b :=
  Answer_sp_rule Z.1 (((env M b).push x).push y)

private theorem reply_of_sat (Z : M.Models ZF) {b w R Γ : M.Domain}
    (hb : Args b w R Γ) (h : Sat M ubMatrix b) (x : M.Domain) :
    ∃ y, Reply (M := M) w R Γ x y := by
  obtain ⟨y, hy⟩ := (sat_iff M _ _).mp h x
  obtain ⟨w', _, p, _, R', _, G', _, hb', hp, hr⟩ := (eval_ubMatrix Z b x y).mp hy
  obtain ⟨rfl, rfl, rfl⟩ := args_unique hb (show Args b w' R' G' from ⟨p, hp, hb'⟩)
  exact ⟨y, hr⟩

private theorem topPhi_of_sat (Z : M.Models ZF) {b w R Γ : M.Domain}
    (hb : Args b w R Γ) (h : Sat M ubMatrix b) : TopPhi (M := M) w R Γ := by
  intro A ha
  obtain ⟨_, base⟩ := reply_of_sat Z hb h b
  refine ⟨(base _ ha).1, ?_⟩
  intro X T f ht hf
  obtainₛ q, hq := ⟪{X, T}⟫
  obtainₛ x, hx := ⟪q ∪ {f}⟫
  obtain ⟨y, hr⟩ := reply_of_sat Z hb h x
  have hX := (hx X).mpr (.inl ((hq _).mpr (.inl rfl)))
  have hT := (hx T).mpr (.inl ((hq _).mpr (.inr rfl)))
  have hF := (hx f).mpr (.inr rfl)
  obtain ⟨z, _, bad | good⟩ := (hr _ ha).2 _ hX _ hT _ hF ht.1 hf
  · exact (bad (ht.2 z)).elim
  · exact ⟨z, good⟩

/-- No appeal to choice or collection for a proper class of topologies.
The two kinds of certificates fit in P((⋃x) ∪ (w × ⋃x)). -/
private theorem sat_of_topPhi (Z : M.Models ZF) {b w R Γ : M.Domain}
    (hb : Args b w R Γ) (h : TopPhi (M := M) w R Γ) : Sat M ubMatrix b := by
  obtain ⟨p, hp, hb⟩ := hb
  apply (sat_iff M _ _).mpr
  intro x
  obtainₛ L, hL := ⟪⋃x⟫
  obtain ⟨P, hP⟩ := ZF.exists_cartesianProduct Z (kp_pair_l (ZF.modelsKP Z)) w L
  obtainₛ B, hB := ⟪L ∪ P⟫
  obtainₛ Y, hY := ⟪𝒫(B)⟫
  obtainₛ q, hq := ⟪{w, p}⟫
  obtainₛ r, hr := ⟪{R, Γ}⟫
  obtainₛ t, ht := ⟪q ∪ r⟫
  obtainₛ y, hy := ⟪Y ∪ t⟫
  have qy : M.MemberSubset q y := fun a ha => (hy a).mpr (.inr ((ht a).mpr (.inl ha)))
  have ry : M.MemberSubset r y := fun a ha => (hy a).mpr (.inr ((ht a).mpr (.inr ha)))
  have pow {S} (hs : M.MemberSubset S B) : M.mem S y := (hy S).mpr (.inl ((hY S).mpr hs))
  refine ⟨y, (eval_ubMatrix Z b x y).mpr ⟨w, qy _ ((hq _).mpr (.inl rfl)),
    p, qy _ ((hq _).mpr (.inr rfl)), R, ry _ ((hr _).mpr (.inl rfl)),
    Γ, ry _ ((hr _).mpr (.inr rfl)), hb, hp, ?_⟩⟩
  intro A ha
  refine ⟨(h A ha).1, ?_⟩
  intro X _ T hT f _ op cont
  have tl : M.MemberSubset T L := fun a ha => (hL a).mpr ⟨T, hT, ha⟩
  by_cases ok : ∀ z, UnionAt (M := M) X T z
  · obtain ⟨F, hf⟩ := (h _ ha).2 X T f ⟨op, ok⟩ cont
    refine ⟨F, pow ?_, .inr hf⟩
    intro a hfa
    obtain ⟨i, hi, U, hU, pair⟩ := hf.1.1.1 _ hfa
    exact (hB a).mpr (.inr ((hP a).mpr ⟨i, hi, U, tl _ hU, pair⟩))
  · obtain ⟨S, hs⟩ : ∃ z, ¬ UnionAt (M := M) X T z :=
      Classical.byContradiction (fun no => ok fun z =>
        Classical.byContradiction fun nh => no ⟨z, nh⟩)
    have sub : M.MemberSubset S T := Classical.byContradiction fun ns =>
      hs (fun st => (ns st).elim)
    exact ⟨S, pow (fun a ha => (hB a).mpr (.inl (tl _ (sub a ha)))), .inl hs⟩

/-- This equivalence holds for all b; both sides fail if b is not a triple. -/
theorem sat_ubMatrix (Z : M.Models ZF) (b : M.Domain) :
    Sat M ubMatrix b ↔ ∃ w R Γ, Args b w R Γ ∧ TopPhi (M := M) w R Γ := by
  constructor
  · intro h
    obtain ⟨y, hy⟩ := (sat_iff M _ _).mp h b
    obtain ⟨w, _, p, _, R, _, Γ, _, hb, hp, _⟩ := (eval_ubMatrix Z b b y).mp hy
    have a : Args b w R Γ := ⟨p, hp, hb⟩
    exact ⟨w, R, Γ, a, topPhi_of_sat Z a h⟩
  · rintro ⟨_, _, _, a, hp⟩
    exact sat_of_topPhi Z a hp

/-- Precisely the external characterization (Theorem 3.2) still required
to identify the tree criterion and the topological one in this model. -/
def FMW (Z : M.Models ZF) : Prop :=
  ∀ {w R A}, Baire_d (kp_pair_l (ZF.modelsKP Z)) w R → M.MemberSubset A R →
    (UniversalBaire (M := M) w R A ↔ TreeUB Z w A)

theorem topPhi_iff_phi (Z : M.Models ZF) {w R Γ : M.Domain}
    (hr : Baire_d (kp_pair_l (ZF.modelsKP Z)) w R) (fmw : FMW Z) :
    TopPhi (M := M) w R Γ ↔ Phi Z w R Γ := by
  constructor
  · exact fun h A ha => ⟨(h _ ha).1, (fmw hr (h _ ha).1).mp (h _ ha).2⟩
  · exact fun h A ha => ⟨(h _ ha).1, (fmw hr (h _ ha).1).mpr (h _ ha).2⟩

theorem topGamma_iff_gamma (Z : M.Models ZF) {w R Γ : M.Domain}
    (hr : Baire_d (kp_pair_l (ZF.modelsKP Z)) w R) (fmw : FMW Z) :
    TopGamma (M := M) w R Γ ↔ Gamma Z w R Γ := by
  have cv (A : M.Domain) : (M.MemberSubset A R ∧ UniversalBaire (M := M) w R A) ↔
      (M.MemberSubset A R ∧ TreeUB Z w A) :=
    ⟨fun h => ⟨h.1, (fmw hr h.1).mp h.2⟩, fun h => ⟨h.1, (fmw hr h.1).mpr h.2⟩⟩
  exact ⟨fun h A => (h A).trans (cv A), fun h A => (h A).trans (cv A).symm⟩

theorem sat_ubMatrix_iff_trueAt (Z : M.Models ZF) {b w R Γ : M.Domain}
    (hb : Args b w R Γ) (hr : Baire_d (kp_pair_l (ZF.modelsKP Z)) w R) (fmw : FMW Z) :
    Sat M ubMatrix b ↔ TrueAt Z b := by
  rw [sat_ubMatrix Z]
  constructor
  · rintro ⟨w', R', Γ', ha, hp⟩
    obtain ⟨rfl, rfl, rfl⟩ := args_unique hb ha
    exact ⟨_, _, _, hb, (topPhi_iff_phi Z hr fmw).mp hp⟩
  · rintro ⟨w', R', Γ', ha, hp⟩
    obtain ⟨rfl, rfl, rfl⟩ := args_unique hb ha
    exact ⟨_, _, _, hb, (topPhi_iff_phi Z hr fmw).mpr hp⟩

end UltimateL.Intro
