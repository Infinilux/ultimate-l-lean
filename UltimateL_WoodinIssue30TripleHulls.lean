import UltimateL_WoodinIssue30PairHulls
/-!
# Issue 30: simultaneous elementary submodels for two full member maps

Close one countable hull of N under all three witness searches.
The two lower hulls are exact preimages. Neither original map is
assumed elementary. The three seed lists can be specified independently.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal FirstOrderSemantics
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing

private theorem issue30_inverse_selection {M N : Structure.{0}}
    (k : FullMap M N) (a : M.Domain) :
    ∃ r : N.Domain → M.Domain, ∀ t x, k.map x = t → r t = x := by
  classical
  refine Classical.axiomOfChoice (r:=fun t a => ∀ x, k.map x = t → a = x) ?_
  intro t
  by_cases h : ∃ x, k.map x = t
  · obtain ⟨x,rfl⟩ := h
    exact ⟨x,fun _ eq => k.inj eq.symm⟩
  · exact ⟨a,fun x eq => (h ⟨x,eq⟩).elim⟩

set_option maxHeartbeats 1800000 in
theorem issue30_triple_hulls {M B N : Structure.{0}}
    (Z : M.Models ZF) (C : B.Models ZFC) (ZN : N.Models ZF)
    (k : FullMap M N) (e : FullMap B N)
    (v : Nat → M.Domain) (u : Nat → B.Domain) (y : Nat → N.Domain) :
    ∃ A E D : Structure.{0}, A.Models ZF ∧ E.Models ZFC ∧ D.Models ZF ∧
      (∃ f : Nat → D.Domain, Function.Surjective f) ∧
      ∃ j : FullMap A D, ∃ l : FullMap E D, ∃ i : A.Domain → M.Domain,
      ∃ h : E.Domain → B.Domain, ∃ b : D.Domain → N.Domain,
      Pe_d (M:=A) (N:=M) i ∧ Pe_d (M:=E) (N:=B) h ∧ Pe_d (M:=D) (N:=N) b ∧
      Function.Injective b ∧
      (∀ x, b (j.map x) = k.map (i x)) ∧ (∀ x, b (l.map x) = e.map (h x)) ∧
      (∀ n, ∃ a, i a = v n) ∧ (∀ n, ∃ c, h c = u n) ∧ (∀ n, ∃ d, b d = y n) := by
  classical
  obtain ⟨r,inv⟩ := issue30_inverse_selection k (v 0)
  obtain ⟨s,other⟩ := issue30_inverse_selection e (u 0)
  obtain ⟨q,hq⟩ := enum_exists_l query_coding_l ⟨[] ,[] ,.truth,0⟩
  obtain ⟨upper,hu⟩ := issue30_skolem (model_l N) (y 0)
  obtain ⟨lower,hl⟩ := issue30_skolem (model_l M) (v 0)
  obtain ⟨right,hr⟩ := issue30_skolem (model_l B) (u 0)
  let start (n : Nat) : N.Domain :=
    let i := Logic.FirstOrder.NatPairing.first n
    let j := Logic.FirstOrder.NatPairing.second n
    if i = 0 then y j else if i = 1 then k.map (v j) else e.map (u j)
  let T : Nat → Nat → N.Domain := Nat.rec start (fun _ g n =>
    let i := Logic.FirstOrder.NatPairing.first n
    let j := Logic.FirstOrder.NatPairing.second n
    if i = 0 then g j else if i = 1 then upper (q j) g else
      if i = 2 then k.map (lower (q j) (r ∘ g)) else e.map (right (q j) (s ∘ g)))
  have old m n : ∃ j, T (m+1) j = T m n := by
    exact ⟨Logic.FirstOrder.NatPairing.pair 0 n,by
      simp only [T,Logic.FirstOrder.NatPairing.first_pair,Logic.FirstOrder.NatPairing.second_pair,↓reduceIte]⟩
  have m0 n : T 0 (Logic.FirstOrder.NatPairing.pair 0 n) = y n := by
    change start (Logic.FirstOrder.NatPairing.pair 0 n) = _
    simp only [start,Logic.FirstOrder.NatPairing.first_pair,Logic.FirstOrder.NatPairing.second_pair,↓reduceIte]
  have m1 n : T 0 (Logic.FirstOrder.NatPairing.pair 1 n) = k.map (v n) := by
    change start (Logic.FirstOrder.NatPairing.pair 1 n) = _
    simp only [start,Logic.FirstOrder.NatPairing.first_pair,Logic.FirstOrder.NatPairing.second_pair,
      Nat.one_ne_zero,↓reduceIte]
  have m2 n : T 0 (Logic.FirstOrder.NatPairing.pair 2 n) = e.map (u n) := by
    change start (Logic.FirstOrder.NatPairing.pair 2 n) = _
    simp only [start,Logic.FirstOrder.NatPairing.first_pair,Logic.FirstOrder.NatPairing.second_pair]
    rfl
  let D : Logic.FirstOrder.Substructure_m (model_l N) := {
    carrier := fun | .set,a => ∃ m n, T m n = a
    nonempty := fun | .set => ⟨y 0,0,_,m0 0⟩
    closed := fun f => nomatch f }
  let A : Logic.FirstOrder.Substructure_m (model_l M) := {
    carrier := fun | .set,a => ∃ m n, T m n = k.map a
    nonempty := fun | .set => ⟨v 0,0,_,m1 0⟩
    closed := fun f => nomatch f }
  let E : Logic.FirstOrder.Substructure_m (model_l B) := {
    carrier := fun | .set,a => ∃ m n, T m n = e.map a
    nonempty := fun | .set => ⟨u 0,0,_,m2 0⟩
    closed := fun f => nomatch f }
  have elD : D.Elementary_m := by
    apply issue30_closed_hull (model_l N) D T (fun _ h => h) old
    intro c m hit
    obtain ⟨j,rfl⟩ := hq c
    refine ⟨upper (q j) (T m),⟨m+1,Logic.FirstOrder.NatPairing.pair 1 j,?_⟩,hu _ _ hit⟩
    simp only [T,Logic.FirstOrder.NatPairing.first_pair,Logic.FirstOrder.NatPairing.second_pair,
      Nat.one_ne_zero,↓reduceIte]
    rfl
  have elA : A.Elementary_m := by
    apply issue30_closed_hull (model_l M) A (fun m => r ∘ T m)
    · rintro a ⟨m,n,e⟩
      exact ⟨m,n,inv _ _ e.symm⟩
    · intro m n
      obtain ⟨j,hj⟩ := old m n
      exact ⟨j,congrArg r hj⟩
    · intro c m hit
      obtain ⟨j,rfl⟩ := hq c
      refine ⟨lower (q j) (r ∘ T m),⟨m+1,Logic.FirstOrder.NatPairing.pair 2 j,?_⟩,hl _ _ hit⟩
      simp only [T,Logic.FirstOrder.NatPairing.first_pair,Logic.FirstOrder.NatPairing.second_pair]
      rfl
  have elE : E.Elementary_m := by
    apply issue30_closed_hull (model_l B) E (fun m => s ∘ T m)
    · rintro a ⟨m,n,e⟩
      exact ⟨m,n,other _ _ e.symm⟩
    · intro m n
      obtain ⟨j,hj⟩ := old m n
      exact ⟨j,congrArg s hj⟩
    · intro c m hit
      obtain ⟨j,rfl⟩ := hq c
      refine ⟨right (q j) (s ∘ T m),⟨m+1,Logic.FirstOrder.NatPairing.pair 3 j,?_⟩,hr _ _ hit⟩
      simp only [T,Logic.FirstOrder.NatPairing.first_pair,Logic.FirstOrder.NatPairing.second_pair]
      rfl
  let A₀ := reduct A.structure_m
  let E₀ := reduct E.structure_m
  let D₀ := reduct D.structure_m
  have ZA : A₀.Models ZF := (submodel_models_l A elA Z.1 ZF).mpr Z
  have CE : E₀.Models ZFC := (submodel_models_l E elE C.1 ZFC).mpr C
  have ZD : D₀.Models ZF := (submodel_models_l D elD ZN.1 ZF).mpr ZN
  let j (x : A₀.Domain) : D₀.Domain := ⟨k.map x.val,x.property⟩
  have ji : Function.Injective j := fun _ _ eq => Subtype.ext (k.inj (congrArg Subtype.val eq))
  have jf (x : A₀.Domain) (b : D₀.Domain) : D₀.mem b (j x) ↔ ∃ a, A₀.mem a x ∧ j a = b := by
    constructor
    · intro h
      obtain ⟨a,ax,eq⟩ := (k.full x.val b.val).mp h
      have ha : A.carrier .set a := by
        change D.carrier .set (k.map a)
        exact eq.symm ▸ b.property
      exact ⟨⟨a,ha⟩,ax,Subtype.ext eq⟩
    · rintro ⟨a,ax,rfl⟩
      exact k.mem.mpr ax
  let l (x : E₀.Domain) : D₀.Domain := ⟨e.map x.val,x.property⟩
  have li : Function.Injective l := fun _ _ eq => Subtype.ext (e.inj (congrArg Subtype.val eq))
  have lf (x : E₀.Domain) (b : D₀.Domain) : D₀.mem b (l x) ↔ ∃ a, E₀.mem a x ∧ l a = b := by
    constructor
    · intro h
      obtain ⟨a,ax,eq⟩ := (e.full x.val b.val).mp h
      have ha : E.carrier .set a := by
        change D.carrier .set (e.map a)
        exact eq.symm ▸ b.property
      exact ⟨⟨a,ha⟩,ax,Subtype.ext eq⟩
    · rintro ⟨a,ax,rfl⟩
      exact e.mem.mpr ax
  refine ⟨A₀,E₀,D₀,ZA,CE,ZD,?_,⟨j,ji,jf⟩,⟨l,li,lf⟩,Subtype.val,Subtype.val,Subtype.val,
    (fun φ hc ρ => submodel_formula_l A elA Z.1 ZA.1 φ hc ρ),
    (fun φ hc ρ => submodel_formula_l E elE C.1 CE.1 φ hc ρ),
    (fun φ hc ρ => submodel_formula_l D elD ZN.1 ZD.1 φ hc ρ),
    (fun _ _ eq => Subtype.ext eq),(fun _ => rfl),(fun _ => rfl),
    (fun n => ⟨⟨v n,0,_,m1 n⟩,rfl⟩),(fun n => ⟨⟨u n,0,_,m2 n⟩,rfl⟩),
    fun n => ⟨⟨y n,0,_,m0 n⟩,rfl⟩⟩
  let enum (n : Nat) : D₀.Domain := ⟨T (Logic.FirstOrder.NatPairing.first n)
    (Logic.FirstOrder.NatPairing.second n),_,_,rfl⟩
  refine ⟨enum,?_⟩
  rintro ⟨b,m,n,h⟩
  exact ⟨Logic.FirstOrder.NatPairing.pair m n,Subtype.ext (by
    simp only [enum,Logic.FirstOrder.NatPairing.first_pair,Logic.FirstOrder.NatPairing.second_pair,h])⟩

#print axioms issue30_triple_hulls
end UltimateL.Intro.WeakCollapse
