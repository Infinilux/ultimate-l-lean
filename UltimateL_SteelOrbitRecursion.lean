import UltimateL_SteelOrbitAlgebra

/-!
# Internal ω orbit recursion (`n ↦ p^n`)

For an internally coded endomap graph `p : X → X` inside a model `M ⊨ ZF`,
this module constructs a single internally coded function graph
`H : ω → X^X` over `M`'s own `ω` (which may be nonstandard) satisfying:

- `H(0) = id_X`
- `H(n⁺) = H(n) ∘ p`

matching the right-composition orientation of `OrbitAlgebra.orbitIter` in
`UltimateL_SteelOrbitAlgebra.lean`.

It also proves commutativity `H(n⁺) = p ∘ H(n)` over `M`'s own `ω`.
All constructions use only `hw.induction`, `ZF.exists_functionSpace`,
`ZF.exists_compositionFunction`, and definable comprehension/function
formation (`obtainₛ`) inside `M`.
-/

namespace UltimateL.Sealing.Measure

open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal

universe u
variable {M : Structure.{u}}

/-- `r` is the identity graph on `X`. -/
set_predicate IsIdGraph / isIdGraph_m (X r) in M :=
  ⟪∀ x y, rd_entry0_sat_l(x, y, r) ↔
    x ∈ X ∧ Formula.satisfies_extensionalEq_iff_eq(x, y)⟫

/-- `s` is the composite graph `r ∘ p` (apply `p` first, then `r`). -/
set_predicate IsCompRight / isCompRight_m (p r s) in M :=
  ⟪∀ x y, rd_entry0_sat_l(x, y, s) ↔
    ∃ z, rd_entry0_sat_l(x, z, p) ∧ rd_entry0_sat_l(z, y, r)⟫

/-- `s` is the composite graph `p ∘ r` (apply `r` first, then `p`). -/
set_predicate IsCompLeft / isCompLeft_m (p r s) in M :=
  ⟪∀ x y, rd_entry0_sat_l(x, y, s) ↔
    ∃ z, rd_entry0_sat_l(x, z, r) ∧ rd_entry0_sat_l(z, y, p)⟫

/-- `g` is a finite approximation of the orbit iterate map `k ↦ p^k`
on the successor segment `n⁺`, taking values in `E = X^X`. -/
set_predicate OrbitApprox / orbitApprox_m (X E p n g) in M :=
  ⟪∃ s, Formula.satisfies_isSuccessor_iff(s, n) ∧ fn0_sat_l(s, E, g) ∧
    (∀ e ∈ s, (∀ z, z ∉ e) → ∀ r, rd_entry0_sat_l(e, r, g) →
      IsIdGraph(X, r)) ∧
    (∀ i ∈ s, ∀ j ∈ s, Formula.satisfies_isSuccessor_iff(j, i) →
      ∀ r t, rd_entry0_sat_l(i, r, g) → rd_entry0_sat_l(j, t, g) →
        IsCompRight(p, r, t))⟫

/-- The graph relation `n ↦ p^n` witnessed by an internal finite approximation. -/
set_predicate OrbitGraph / orbitGraph_m (X E p n r) in M :=
  ⟪∃ g, OrbitApprox(X, E, p, n, g) ∧ rd_entry0_sat_l(n, r, g)⟫

section InternalOrbitRecursion

variable (Z : M.Models ZF)
include Z
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- Pure first-order extensional equality (avoids closure-proof issues inside `obtainₛ`). -/
set_predicate EqSet / eqSet_m (a b) in M :=
  ⟪∀ w, w ∈ a ↔ w ∈ b⟫

/-- In `M ⊨ ZF`, the predecessor of a successor ordinal is unique. -/
private theorem succ_pred_unique {s i k : M.Domain}
    (ok : M.IsOrdinal k)
    (hi : M.SuccessorOf s i) (hk : M.SuccessorOf s k) : i = k := by
  have h1 : M.mem k i ∨ M.SameMembers k i := (hi k).mp hk.predecessor_mem
  have h2 : M.mem i k ∨ M.SameMembers i k := (hk i).mp hi.predecessor_mem
  rcases h1 with hki | hki
  · rcases h2 with hik | hik
    · have kk : M.mem k k := ok.transitive i hik k hki
      exact (KP.mem_irrefl_d (ZF.modelsKP Z) k kk).elim
    · exact Z.1.eq_of_same_members i k hik
  · exact (Z.1.eq_of_same_members k i hki).symm

/-- Two `Fn0_d` graphs on the same domain with identical `Rd_entry_d` edges
are extensionally equal. -/
private theorem fn0_eq_of_iff_edges {X Y f g : M.Domain}
    (ff : Fn0_d (M := M) X Y f) (fg : Fn0_d (M := M) X Y g)
    (same : ∀ x y, Rd_entry_d (M := M) x y f ↔ Rd_entry_d (M := M) x y g) :
    f = g := by
  refine Fn0_d.ext_l Z.1 ff fg ?_
  intro x hx
  obtain ⟨y, _, xy⟩ := ff.2.1 x hx
  exact ⟨y, xy, (same x y).mp xy⟩

/-- Existence of the internal identity graph `id_X : X → X`. -/
theorem orbitId_exists {X : M.Domain} :
    ∃ idX, Fn0_d (M := M) X X idX ∧ IsIdGraph (M := M) X idX := by
  obtainₛ idX, fid, eid :=
    ⟪x ∈ X ↦ y ∈ X | y ∈ X ∧ EqSet(x, y)⟫ using I
  case total =>
    intro x hx
    exact ⟨x, hx, fun _ => Iff.rfl⟩
  case unique =>
    rintro x _ y z ⟨_, hy⟩ ⟨_, hz⟩
    exact (Z.1.eq_of_same_members x y hy).symm.trans (Z.1.eq_of_same_members x z hz)
  refine ⟨idX, fn0_of_function_l (ZF.modelsKP Z) fid, ?_⟩
  intro x y
  constructor
  · intro xy
    obtain ⟨hx, _, hxy⟩ := (eid x y).mp xy
    exact ⟨hx, Z.1.eq_of_same_members x y hxy⟩
  · rintro ⟨hx, hxy⟩
    have hy : M.mem y X := hxy ▸ hx
    exact (eid x y).mpr ⟨hx, hy, hxy ▸ fun _ => Iff.rfl⟩

/-- Right composition: given `p : X → X` and `r : X → X`, constructs `r ∘ p : X → X`. -/
theorem orbitCompRight_exists {X p r : M.Domain}
    (fp : Fn0_d (M := M) X X p) (fr : Fn0_d (M := M) X X r) :
    ∃ s, Fn0_d (M := M) X X s ∧ IsCompRight (M := M) p r s := by
  obtain ⟨s, fs, comp⟩ := ZF.exists_compositionFunction Z I
    (fn0_function_l (ZF.modelsKP Z) fp)
    (fn0_function_l (ZF.modelsKP Z) fr)
  refine ⟨s, fn0_of_function_l (ZF.modelsKP Z) fs, ?_⟩
  intro x y
  constructor
  · intro hxy
    exact ((comp x y).mp hxy).2
  · rintro ⟨z, hxz, hzy⟩
    exact (comp x y).mpr ⟨(fp.bound_l hxz).1, z, hxz, hzy⟩

/-- Uniqueness of any two `OrbitApprox` witnesses (indexed by `n₁, n₂ ∈ ω`)
on all common indices `k ∈ ω`. -/
theorem orbitApprox_agree_omega {ω X E p n₁ n₂ g₁ g₂ k : M.Domain}
    (hw : M.IsOmega ω)
    (space : M.IsFunctionSpace I E X X)
    (hn₁ : M.mem n₁ ω) (hn₂ : M.mem n₂ ω)
    (h₁ : OrbitApprox (M := M) X E p n₁ g₁)
    (h₂ : OrbitApprox (M := M) X E p n₂ g₂)
    (hk : M.mem k ω) :
    ∀ s₁ s₂, M.SuccessorOf s₁ n₁ → M.SuccessorOf s₂ n₂ →
      M.mem k s₁ → M.mem k s₂ →
      ∀ r₁ r₂, Rd_entry_d (M := M) k r₁ g₁ → Rd_entry_d (M := M) k r₂ g₂ →
        r₁ = r₂ := by
  have trans_succ {n s : M.Domain} (hn : M.mem n ω) (hs : M.SuccessorOf s n) :
      ∀ a b, M.mem a s → M.mem b a → M.mem b s := by
    intro a b ha hba
    rcases (hs a).mp ha with han | han
    · exact (hs b).mpr (.inl ((hw.members_areOrdinals (ZF.modelsKP Z) n hn).transitive a han b hba))
    · have : a = n := Z.1.eq_of_same_members a n han
      subst a
      exact (hs b).mpr (.inl hba)
  apply hw.induction
    (fun k => ∀ s₁ s₂, M.SuccessorOf s₁ n₁ → M.SuccessorOf s₂ n₂ →
      M.mem k s₁ → M.mem k s₂ →
      ∀ r₁ r₂, Rd_entry_d (M := M) k r₁ g₁ → Rd_entry_d (M := M) k r₂ g₂ →
        r₁ = r₂) _ _ _ k hk
  · obtainₛ B, hB :=
      ⟪k ∈ ω | ∀ s₁ s₂, Formula.satisfies_isSuccessor_iff(s₁, n₁) →
        Formula.satisfies_isSuccessor_iff(s₂, n₂) → k ∈ s₁ → k ∈ s₂ →
        ∀ r₁ r₂, rd_entry0_sat_l(k, r₁, g₁) → rd_entry0_sat_l(k, r₂, g₂) →
          EqSet(r₁, r₂)⟫ using I
    exact ⟨B, fun k => (hB k).trans (and_congr_right fun _ =>
      forall_congr' fun s₁ => forall_congr' fun s₂ =>
      imp_congr_right fun _ => imp_congr_right fun _ =>
      imp_congr_right fun _ => imp_congr_right fun _ =>
      forall_congr' fun r₁ => forall_congr' fun r₂ =>
      imp_congr_right fun _ => imp_congr_right fun _ =>
      ⟨fun h => Z.1.eq_of_same_members r₁ r₂ h, fun h => h ▸ fun _ => Iff.rfl⟩)⟩
  · intro o ho s₁ s₂ hs₁ hs₂ ho₁ ho₂ r₁ r₂ hr₁ hr₂
    obtain ⟨t₁, ht₁, fg₁, base₁, _⟩ := h₁
    obtain ⟨t₂, ht₂, fg₂, base₂, _⟩ := h₂
    have eq₁ : t₁ = s₁ := ht₁.eq Z.1 hs₁
    have eq₂ : t₂ = s₂ := ht₂.eq Z.1 hs₂
    subst t₁; subst t₂
    have id₁ : IsIdGraph (M := M) X r₁ := base₁ o ho₁ ho r₁ hr₁
    have id₂ : IsIdGraph (M := M) X r₂ := base₂ o ho₂ ho r₂ hr₂
    have fr₁ : Fn0_d (M := M) X X r₁ :=
      fn0_of_function_l (ZF.modelsKP Z) ((space r₁).mp (fg₁.bound_l hr₁).2)
    have fr₂ : Fn0_d (M := M) X X r₂ :=
      fn0_of_function_l (ZF.modelsKP Z) ((space r₂).mp (fg₂.bound_l hr₂).2)
    exact fn0_eq_of_iff_edges Z fr₁ fr₂ (fun x y => (id₁ x y).trans (id₂ x y).symm)
  · intro i _ ih j hj s₁ s₂ hs₁ hs₂ hj₁ hj₂ r₁ r₂ hr₁ hr₂
    obtain ⟨t₁, ht₁, fg₁, _, step₁⟩ := h₁
    obtain ⟨t₂, ht₂, fg₂, _, step₂⟩ := h₂
    have eq₁ : t₁ = s₁ := ht₁.eq Z.1 hs₁
    have eq₂ : t₂ = s₂ := ht₂.eq Z.1 hs₂
    subst t₁; subst t₂
    have hi₁ : M.mem i s₁ := trans_succ hn₁ hs₁ j i hj₁ hj.predecessor_mem
    have hi₂ : M.mem i s₂ := trans_succ hn₂ hs₂ j i hj₂ hj.predecessor_mem
    obtain ⟨u₁, _, iu₁⟩ := fg₁.2.1 i hi₁
    obtain ⟨u₂, _, iu₂⟩ := fg₂.2.1 i hi₂
    have u_eq : u₁ = u₂ := ih s₁ s₂ hs₁ hs₂ hi₁ hi₂ u₁ u₂ iu₁ iu₂
    subst u₂
    have c₁ : IsCompRight (M := M) p u₁ r₁ := step₁ i hi₁ j hj₁ hj u₁ r₁ iu₁ hr₁
    have c₂ : IsCompRight (M := M) p u₁ r₂ := step₂ i hi₂ j hj₂ hj u₁ r₂ iu₂ hr₂
    have fr₁ : Fn0_d (M := M) X X r₁ :=
      fn0_of_function_l (ZF.modelsKP Z) ((space r₁).mp (fg₁.bound_l hr₁).2)
    have fr₂ : Fn0_d (M := M) X X r₂ :=
      fn0_of_function_l (ZF.modelsKP Z) ((space r₂).mp (fg₂.bound_l hr₂).2)
    exact fn0_eq_of_iff_edges Z fr₁ fr₂ (fun x y => (c₁ x y).trans (c₂ x y).symm)

/-- Existence of a finite orbit approximation `g : n⁺ → X^X` for every `n ∈ ω`
(possibly nonstandard), proved by internal `ω`-induction. -/
theorem orbitApprox_exists {ω X E p n : M.Domain}
    (hw : M.IsOmega ω)
    (space : M.IsFunctionSpace I E X X)
    (fp : Fn0_d (M := M) X X p)
    (hn : M.mem n ω) :
    ∃ g, OrbitApprox (M := M) X E p n g := by
  obtain ⟨idX, fidX, isId⟩ := orbitId_exists Z (X := X)
  have idMem : M.mem idX E := (space idX).mpr (fn0_function_l (ZF.modelsKP Z) fidX)
  apply hw.induction (fun n => ∃ g, OrbitApprox (M := M) X E p n g) _ _ _ n hn
  · obtainₛ B, hB := ⟪n ∈ ω | ∃ g, OrbitApprox(X, E, p, n, g)⟫ using I
    exact ⟨B, hB⟩
  · intro o ho
    obtain ⟨e, he, eω⟩ := hw.1.1
    have o_eq : o = e := Z.1.eq_of_same_members o e (fun x => iff_of_false (ho x) (he x))
    have oω : M.mem o ω := o_eq ▸ eω
    obtain ⟨s, hs, _⟩ := hw.1.2 o oω
    obtainₛ g, fg, eg :=
      ⟪i ∈ s ↦ r ∈ E | r ∈ E ∧ EqSet(r, idX)⟫ using I
    case total =>
      intro i _
      exact ⟨idX, idMem, fun _ => Iff.rfl⟩
    case unique =>
      rintro i _ r₁ r₂ ⟨_, hr₁⟩ ⟨_, hr₂⟩
      exact (Z.1.eq_of_same_members r₁ idX hr₁).trans (Z.1.eq_of_same_members r₂ idX hr₂).symm
    refine ⟨g, s, hs, fn0_of_function_l (ZF.modelsKP Z) fg, ?_, ?_⟩
    · intro e' _ _ r er
      have eq : r = idX := Z.1.eq_of_same_members r idX ((eg e' r).mp er).2.2
      exact eq ▸ isId
    · intro i _ j hj hij _ _ _ _
      rcases (hs j).mp hj with hjo | hjo
      · exact (ho j hjo).elim
      · have : j = o := Z.1.eq_of_same_members j o hjo
        subst j
        exact (ho i hij.predecessor_mem).elim
  · intro k hk ih m hm
    obtain ⟨g, s, hs, fg, base, step⟩ := ih
    obtain ⟨r, hrE, kr⟩ := fg.2.1 k hs.predecessor_mem
    have fr : Fn0_d (M := M) X X r := fn0_of_function_l (ZF.modelsKP Z) ((space r).mp hrE)
    obtain ⟨t, ft, isComp⟩ := orbitCompRight_exists Z fp fr
    have htE : M.mem t E := (space t).mpr (fn0_function_l (ZF.modelsKP Z) ft)
    have hs_eq : s = m := hs.eq Z.1 hm
    subst s
    have mω : M.mem m ω := by
      obtain ⟨n', hn', n'ω⟩ := hw.1.2 k hk
      exact (hm.eq Z.1 hn') ▸ n'ω
    obtain ⟨s', hs', _⟩ := hw.1.2 m mω
    obtainₛ g', fg', eg' :=
      ⟪i ∈ s' ↦ u ∈ E |
        u ∈ E ∧
          ((i ∈ m ∧ rd_entry0_sat_l(i, u, g)) ∨
           (EqSet(i, m) ∧ EqSet(u, t)))⟫ using I
    case total =>
      intro i hi
      rcases (hs' i).mp hi with him | him
      · obtain ⟨u, huE, iu⟩ := fg.2.1 i him
        exact ⟨u, huE, .inl ⟨him, iu⟩⟩
      · exact ⟨t, htE, .inr ⟨him, fun _ => Iff.rfl⟩⟩
    case unique =>
      rintro i _ u₁ u₂ ⟨_, h₁⟩ ⟨_, h₂⟩
      rcases h₁ with ⟨him, iu₁⟩ | ⟨him, hu₁⟩
      · rcases h₂ with ⟨_, iu₂⟩ | ⟨him', _⟩
        · exact unique_edge fg iu₁ iu₂
        · have : i = m := Z.1.eq_of_same_members i m him'
          subst i
          exact (KP.mem_irrefl_d (ZF.modelsKP Z) m him).elim
      · have : i = m := Z.1.eq_of_same_members i m him
        subst i
        rcases h₂ with ⟨hmm, _⟩ | ⟨_, hu₂⟩
        · exact (KP.mem_irrefl_d (ZF.modelsKP Z) m hmm).elim
        · exact (Z.1.eq_of_same_members u₁ t hu₁).trans (Z.1.eq_of_same_members u₂ t hu₂).symm
    refine ⟨g', s', hs', fn0_of_function_l (ZF.modelsKP Z) fg', ?_, ?_⟩
    · intro e _ hempty u eu
      rcases ((eg' e u).mp eu).2.2 with ⟨he', eug⟩ | ⟨hem, _⟩
      · exact base e he' hempty u eug
      · have : e = m := Z.1.eq_of_same_members e m hem
        subst e
        exact (hempty k hm.predecessor_mem).elim
    · intro i hi j hj hij u₁ u₂ iu₁ iu₂
      rcases (hs' j).mp hj with hjm | hjm
      · have him : M.mem i m := by
          rcases (hm j).mp hjm with hjk | hjk
          · exact (hm i).mpr (.inl
              ((hw.members_areOrdinals (ZF.modelsKP Z) k hk).transitive j hjk i hij.predecessor_mem))
          · have : j = k := Z.1.eq_of_same_members j k hjk
            subst j
            exact (hm i).mpr (.inl hij.predecessor_mem)
        have h1 : Rd_entry_d (M := M) i u₁ g := by
          rcases ((eg' i u₁).mp iu₁).2.2 with ⟨_, h⟩ | ⟨eq, _⟩
          · exact h
          · have : i = m := Z.1.eq_of_same_members i m eq
            subst i
            exact (KP.mem_irrefl_d (ZF.modelsKP Z) m him).elim
        have h2 : Rd_entry_d (M := M) j u₂ g := by
          rcases ((eg' j u₂).mp iu₂).2.2 with ⟨_, h⟩ | ⟨eq, _⟩
          · exact h
          · have : j = m := Z.1.eq_of_same_members j m eq
            subst j
            exact (KP.mem_irrefl_d (ZF.modelsKP Z) m hjm).elim
        exact step i him j hjm hij u₁ u₂ h1 h2
      · have hj_eq : j = m := Z.1.eq_of_same_members j m hjm
        subst j
        have hik : i = k :=
          succ_pred_unique Z (hw.members_areOrdinals (ZF.modelsKP Z) k hk) hij hm
        subst i
        have h1 : Rd_entry_d (M := M) k u₁ g := by
          rcases ((eg' k u₁).mp iu₁).2.2 with ⟨_, h⟩ | ⟨eq, _⟩
          · exact h
          · have : k = m := Z.1.eq_of_same_members k m eq
            subst k
            exact (KP.mem_irrefl_d (ZF.modelsKP Z) m hm.predecessor_mem).elim
        have hu1 : u₁ = r := unique_edge fg h1 kr
        have hu2 : u₂ = t := by
          rcases ((eg' m u₂).mp iu₂).2.2 with ⟨hmm, _⟩ | ⟨_, h⟩
          · exact (KP.mem_irrefl_d (ZF.modelsKP Z) m hmm).elim
          · exact Z.1.eq_of_same_members u₂ t h
        subst u₁; subst u₂
        exact isComp

/-- **Internal `ω` Orbit Recursion:**
Inside `M ⊨ ZF`, for any internally coded endomap graph `p : X → X`, there
exists a single internally coded function graph `H : ω → X^X` over `M`'s own
(possibly nonstandard) `ω` satisfying `H(0) = id_X` and `H(n⁺) = H(n) ∘ p`. -/
theorem orbitIter_exists {ω X p : M.Domain}
    (hw : M.IsOmega ω)
    (fp : Fn0_d (M := M) X X p) :
    ∃ E H,
      M.IsFunctionSpace I E X X ∧
      Fn0_d (M := M) ω E H ∧
      (∀ e r, (∀ z, ¬ M.mem z e) → Rd_entry_d (M := M) e r H →
        IsIdGraph (M := M) X r) ∧
      (∀ n m, M.mem n ω → M.SuccessorOf m n →
        ∀ r s, Rd_entry_d (M := M) n r H → Rd_entry_d (M := M) m s H →
          IsCompRight (M := M) p r s) := by
  obtain ⟨E, space⟩ := ZF.exists_functionSpace Z I X X
  obtainₛ H, fH, eH :=
    ⟪n ∈ ω ↦ r ∈ E | r ∈ E ∧ OrbitGraph(X, E, p, n, r)⟫ using I
  case total =>
    intro n hn
    obtain ⟨g, hg⟩ := orbitApprox_exists Z hw space fp hn
    have hg_copy := hg
    obtain ⟨s, hs, fg, _, _⟩ := hg_copy
    obtain ⟨r, hrE, nr⟩ := fg.2.1 n hs.predecessor_mem
    exact ⟨r, hrE, g, hg, nr⟩
  case unique =>
    rintro n hn r₁ r₂ ⟨_, g₁, hg₁, nr₁⟩ ⟨_, g₂, hg₂, nr₂⟩
    have hg₁_copy := hg₁
    have hg₂_copy := hg₂
    obtain ⟨s₁, hs₁, _, _, _⟩ := hg₁_copy
    obtain ⟨s₂, hs₂, _, _, _⟩ := hg₂_copy
    exact orbitApprox_agree_omega Z hw space hn hn hg₁ hg₂ hn
      s₁ s₂ hs₁ hs₂ hs₁.predecessor_mem hs₂.predecessor_mem r₁ r₂ nr₁ nr₂
  refine ⟨E, H, space, fn0_of_function_l (ZF.modelsKP Z) fH, ?_, ?_⟩
  · intro e r he er
    obtain ⟨g, ⟨s, hs, _, base, _⟩, eg⟩ := ((eH e r).mp er).2.2
    exact base e hs.predecessor_mem he r eg
  · intro n m hn hm r s nr ms
    obtain ⟨g₁, hg₁, nr₁⟩ := ((eH n r).mp nr).2.2
    obtain ⟨g₂, hg₂, ms₂⟩ := ((eH m s).mp ms).2.2
    have hg₁_copy := hg₁
    have hg₂_copy := hg₂
    obtain ⟨t₂, ht₂, fg₂, _, step₂⟩ := hg₂_copy
    have nm_in : M.mem n t₂ := (ht₂ n).mpr (.inl hm.predecessor_mem)
    obtain ⟨r', _, nr'⟩ := fg₂.2.1 n nm_in
    obtain ⟨t₁, ht₁, _, _, _⟩ := hg₁_copy
    have hmω : M.mem m ω := by
      obtain ⟨m', hm', m'ω⟩ := hw.1.2 n hn
      exact (hm.eq Z.1 hm') ▸ m'ω
    have rr' : r = r' := orbitApprox_agree_omega Z hw space hn hmω hg₁ hg₂ hn
      t₁ t₂ ht₁ ht₂ ht₁.predecessor_mem nm_in r r' nr₁ nr'
    subst r'
    exact step₂ n nm_in m ht₂.predecessor_mem hm r s nr' ms₂

/-- Commutativity over `M`'s `ω`: `p^n ∘ p = p ∘ p^n` for every `n ∈ ω`. -/
theorem orbitIter_comm {ω X E p H n : M.Domain}
    (hw : M.IsOmega ω)
    (fp : Fn0_d (M := M) X X p)
    (fH : Fn0_d (M := M) ω E H)
    (base : ∀ e r, (∀ z, ¬ M.mem z e) → Rd_entry_d (M := M) e r H →
      IsIdGraph (M := M) X r)
    (step : ∀ n m, M.mem n ω → M.SuccessorOf m n →
      ∀ r s, Rd_entry_d (M := M) n r H → Rd_entry_d (M := M) m s H →
        IsCompRight (M := M) p r s)
    (hn : M.mem n ω) :
    ∀ r s, Rd_entry_d (M := M) n r H →
      ∀ m, M.SuccessorOf m n → Rd_entry_d (M := M) m s H →
        IsCompLeft (M := M) p r s := by
  apply hw.induction
    (fun n => ∀ r s, Rd_entry_d (M := M) n r H →
      ∀ m, M.SuccessorOf m n → Rd_entry_d (M := M) m s H →
        IsCompLeft (M := M) p r s) _ _ _ n hn
  · obtainₛ B, hB :=
      ⟪n ∈ ω | ∀ r s, rd_entry0_sat_l(n, r, H) →
        ∀ m, Formula.satisfies_isSuccessor_iff(m, n) → rd_entry0_sat_l(m, s, H) →
          IsCompLeft(p, r, s)⟫ using I
    exact ⟨B, hB⟩
  · intro o ho r s hr m hm ms
    have hId : IsIdGraph (M := M) X r := base o r ho hr
    have oω : M.mem o ω := (fH.bound_l hr).1
    have hRight : IsCompRight (M := M) p r s := step o m oω hm r s hr ms
    intro x y
    constructor
    · intro hxy
      obtain ⟨z, hxz, hzy⟩ := (hRight x y).mp hxy
      obtain ⟨_, rfl⟩ := (hId z y).mp hzy
      have hx : M.mem x X := (fp.bound_l hxz).1
      exact ⟨x, (hId x x).mpr ⟨hx, rfl⟩, hxz⟩
    · rintro ⟨z, hxz, hzy⟩
      obtain ⟨_, rfl⟩ := (hId x z).mp hxz
      have hy : M.mem y X := (fp.bound_l hzy).2
      exact (hRight x y).mpr ⟨y, hzy, (hId y y).mpr ⟨hy, rfl⟩⟩
  · intro k hk ih n' hn' r s hr m hm ms
    obtain ⟨r₀, _, kr₀⟩ := fH.2.1 k hk
    have n'ω : M.mem n' ω := (fH.bound_l hr).1
    have hRight₀ : IsCompRight (M := M) p r₀ r := step k n' hk hn' r₀ r kr₀ hr
    have hLeft₀ : IsCompLeft (M := M) p r₀ r := ih r₀ r kr₀ n' hn' hr
    have hRight : IsCompRight (M := M) p r s := step n' m n'ω hm r s hr ms
    intro x y
    constructor
    · intro hxy
      obtain ⟨z, hxz, hzy⟩ := (hRight x y).mp hxy
      obtain ⟨w, hzw, hwy⟩ := (hLeft₀ z y).mp hzy
      exact ⟨w, (hRight₀ x w).mpr ⟨z, hxz, hzw⟩, hwy⟩
    · rintro ⟨w, hxw, hwy⟩
      obtain ⟨z, hxz, hzw⟩ := (hRight₀ x w).mp hxw
      exact (hRight x y).mpr ⟨z, hxz, (hLeft₀ z y).mpr ⟨w, hzw, hwy⟩⟩

end InternalOrbitRecursion

end UltimateL.Sealing.Measure
