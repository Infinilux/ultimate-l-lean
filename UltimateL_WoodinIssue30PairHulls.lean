import UltimateL_WoodinIssue30CaptureCountable
/-!
# Issue 30: simultaneous elementary hulls for an arbitrary full map

Take one countable upper hull closed under both witness searches.
The lower hull is the exact inverse image of this hull. The inverse
image requirement is what preserves fullness, even for externally
ill-founded structures. No elementarity of the original full map is
used. The enumeration follows YesMetaZFC's countable_elementary_with_l.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal FirstOrderSemantics
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
section
open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder Automation.RelationalTranslation Automation.ModelClosure

theorem issue30_closed_hull (P : Logic.FirstOrder.Structure.{0,0,0,0} ℒ)
    (A : Substructure_m P) (T : Nat → Nat → P.Carrier .set)
    (inside : ∀ x, A.carrier .set x → ∃ m n, T m n = x)
    (next : ∀ m n, ∃ j, T (m+1) j = T m n)
    (witness : ∀ c m, (∃ x, query_holds_l P c (T m) x) →
      ∃ x, A.carrier .set x ∧ query_holds_l P c (T m) x) : A.Elementary_m := by
  have lift {k l : Nat} (h : k ≤ l) {a} (ha : ∃ n, T k n = a) : ∃ n, T l n = a := by
    induction h with
    | refl => exact ha
    | step h ih =>
      obtain ⟨n,hn⟩ := ih
      obtain ⟨j,hj⟩ := next _ n
      exact ⟨j,hj.trans hn⟩
  have stage {ss} (a : Assignment P ss) (ha : ∀ {s} (i : Variable ss s), A.carrier s (a i)) :
      ∃ k, ∀ {s} (i : Variable ss s), ∃ n, T k n = (by cases s; exact a i) := by
    induction ss with
    | nil => exact ⟨0,fun i => nomatch i⟩
    | cons s ss ih =>
      cases s
      obtain ⟨k,n,hn⟩ := inside _ (ha .here)
      obtain ⟨l,hl⟩ := ih (fun i => a (.there i)) (fun i => ha (.there i))
      refine ⟨max k l,fun i => ?_⟩
      cases i with
      | here => exact lift (Nat.le_max_left k l) ⟨n,hn⟩
      | there i => exact lift (Nat.le_max_right k l) (hl i)
  apply A.tarski_vaught_m.mpr
  intro b f s φ ρ hρ hex
  cases s
  obtain ⟨k,hk⟩ := stage ρ.boundVal hρ.1
  obtain ⟨l,hl⟩ := stage ρ.freeVal hρ.2
  let m := max k l
  obtain ⟨nb,hb⟩ := values_hits_l P (T m) ρ.boundVal (fun i => lift (Nat.le_max_left k l) (hk i))
  obtain ⟨nf,hf⟩ := values_hits_l P (T m) ρ.freeVal (fun i => lift (Nat.le_max_right k l) (hl i))
  let n := NatPairing.pair nb nf
  have henv : env_enum_l P (T m) b f n = ρ := by
    apply Logic.FirstOrder.Env.ext
    · intro s i
      simp only [env_enum_l,n,NatPairing.first_pair,hb,assignment_values]
    · intro s i
      simp only [env_enum_l,n,NatPairing.second_pair,hf,assignment_values]
  let c : Query_code_l := ⟨.set :: b,f,φ,n⟩
  have hit : ∃ x, query_holds_l P c (T m) x := by simpa only [query_holds_l,c,henv] using hex
  simpa only [query_holds_l,c,henv] using witness c m hit

theorem issue30_skolem (P : Logic.FirstOrder.Structure.{0,0,0,0} ℒ)
    (base : P.Carrier .set) :
    ∃ W : Query_code_l → (Nat → P.Carrier .set) → P.Carrier .set,
    ∀ c g, (∃ x, query_holds_l P c g x) → query_holds_l P c g (W c g) := by
  classical
  have one c g : ∃ w, (∃ x, query_holds_l P c g x) → query_holds_l P c g w := by
    by_cases h : ∃ x, query_holds_l P c g x
    · obtain ⟨x,hx⟩ := h
      exact ⟨x,fun _ => hx⟩
    · exact ⟨base,fun hit => (h hit).elim⟩
  exact Classical.axiomOfChoice (fun c => Classical.axiomOfChoice (one c))
end

theorem issue30_pair_hulls {M N : Structure.{0}} (C : M.Models ZFC) (ZN : N.Models ZF)
    (k : FullMap M N) (v : Nat → M.Domain) (y : N.Domain) :
    ∃ A B : Structure.{0}, A.Models ZFC ∧ B.Models ZF ∧
    (∃ e : Nat → B.Domain, Function.Surjective e) ∧
    ∃ j : FullMap A B, ∃ i : A.Domain → M.Domain, ∃ u : B.Domain → N.Domain,
    Pe_d (M:=A) (N:=M) i ∧ Pe_d (M:=B) (N:=N) u ∧
      (∀ x, u (j.map x) = k.map (i x)) ∧ (∀ n, ∃ a, i a = v n) ∧ ∃ b, u b = y := by
  classical
  have back (t : N.Domain) : ∃ a, ∀ x, k.map x = t → a = x := by
    by_cases h : ∃ x, k.map x = t
    · obtain ⟨x,rfl⟩ := h
      exact ⟨x,fun _ eq => k.inj eq.symm⟩
    · exact ⟨v 0,fun x eq => (h ⟨x,eq⟩).elim⟩
  obtain ⟨r,inv⟩ := Classical.axiomOfChoice back
  obtain ⟨q,hq⟩ := enum_exists_l query_coding_l ⟨[] ,[] ,.truth,0⟩
  obtain ⟨upper,hu⟩ := issue30_skolem (model_l N) y
  obtain ⟨lower,hl⟩ := issue30_skolem (model_l M) (v 0)
  let start : Nat → N.Domain := fun n => Nat.casesOn n y (fun m => k.map (v m))
  let T : Nat → Nat → N.Domain := Nat.rec start (fun _ g n =>
    let i := Logic.FirstOrder.NatPairing.first n
    let j := Logic.FirstOrder.NatPairing.second n
    if i = 0 then g j else if i = 1 then upper (q j) g else k.map (lower (q j) (r ∘ g)))
  have old m n : ∃ j, T (m+1) j = T m n := by
    exact ⟨Logic.FirstOrder.NatPairing.pair 0 n,by
      simp only [T,Logic.FirstOrder.NatPairing.first_pair,Logic.FirstOrder.NatPairing.second_pair,↓reduceIte]⟩
  let B : Logic.FirstOrder.Substructure_m (model_l N) := {
    carrier := fun | .set,a => ∃ m n, T m n = a
    nonempty := fun | .set => ⟨y,0,0,rfl⟩
    closed := fun f => nomatch f }
  let A : Logic.FirstOrder.Substructure_m (model_l M) := {
    carrier := fun | .set,a => ∃ m n, T m n = k.map a
    nonempty := fun | .set => ⟨v 0,0,1,rfl⟩
    closed := fun f => nomatch f }
  have elB : B.Elementary_m := by
    apply issue30_closed_hull (model_l N) B T (fun _ h => h) old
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
  let A₀ := reduct A.structure_m
  let B₀ := reduct B.structure_m
  have CA : A₀.Models ZFC := (submodel_models_l A elA C.1 ZFC).mpr C
  have ZB : B₀.Models ZF := (submodel_models_l B elB ZN.1 ZF).mpr ZN
  let j (x : A₀.Domain) : B₀.Domain := ⟨k.map x.val,x.property⟩
  have ji : Function.Injective j := fun _ _ eq => Subtype.ext (k.inj (congrArg Subtype.val eq))
  have jf (x : A₀.Domain) (b : B₀.Domain) : B₀.mem b (j x) ↔ ∃ a, A₀.mem a x ∧ j a = b := by
    constructor
    · intro h
      obtain ⟨a,ax,eq⟩ := (k.full x.val b.val).mp h
      have ha : A.carrier .set a := by
        change B.carrier .set (k.map a)
        exact eq.symm ▸ b.property
      exact ⟨⟨a,ha⟩,ax,Subtype.ext eq⟩
    · rintro ⟨a,ax,rfl⟩
      exact k.mem.mpr ax
  refine ⟨A₀,B₀,CA,ZB,?_,⟨j,ji,jf⟩,Subtype.val,Subtype.val,
    (fun φ hc ρ => submodel_formula_l A elA C.1 CA.1 φ hc ρ),
    (fun φ hc ρ => submodel_formula_l B elB ZN.1 ZB.1 φ hc ρ),
    (fun _ => rfl),(fun n => ⟨⟨v n,0,n+1,rfl⟩,rfl⟩),⟨y,0,0,rfl⟩,rfl⟩
  let enum (n : Nat) : B₀.Domain := ⟨T (Logic.FirstOrder.NatPairing.first n)
    (Logic.FirstOrder.NatPairing.second n),_,_,rfl⟩
  refine ⟨enum,?_⟩
  rintro ⟨b,m,n,h⟩
  exact ⟨Logic.FirstOrder.NatPairing.pair m n,Subtype.ext (by
    simp only [enum,Logic.FirstOrder.NatPairing.first_pair,Logic.FirstOrder.NatPairing.second_pair,h])⟩

#print axioms issue30_closed_hull
#print axioms issue30_skolem
#print axioms issue30_pair_hulls
end UltimateL.Intro.WeakCollapse
