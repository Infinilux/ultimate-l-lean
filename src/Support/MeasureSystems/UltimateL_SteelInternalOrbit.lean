import UltimateL_SteelOrbitAlgebra
import YesMetaZFC.SetTheory.Card.FiniteSequenceRecursion

/-!
# Internal finite orbit word map over an arbitrary internal `ω`

Given an internal endomap `p : X → X` in a model `M ⊨ ZF` and an internal `ω`
(possibly nonstandard), we construct a single internally coded function graph
`W` with domain `ω` such that for every internal `n ∈ ω`, `W(n)` is the
internal function graph

  `orbit_n : X → X^n,  x ↦ (p^(n-1)(x), ..., p(x), x)`.

The recursion step is:
  * `orbit_0(x) = ∅`
  * `orbit_{m+1}(x) = orbit_m(p(x)) ∪ {(m, x)}`.

Because the recursion extends words at index `m` while applying `p` to the
argument, the internal prefix-restriction identity

  `prefix_* (orbitMap_{n+1,*} μ) = orbitMap_{n,*} (p_* μ)`

matches `Ed_push_d` and `Rq_project_at_d` directly for every internal `n ∈ ω`.
-/

namespace UltimateL.Sealing.Measure

open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal

universe u
variable {M : Structure.{u}}

section Predicates

variable (K : M.Models KP)

/-- `s` is the snoc of `(m, x)` onto the function graph `r`:
`s = r ∪ {(m, x)}` (intended when `dom(r) = m`, so `m ∉ dom(r)`). -/
set_predicate OrbitSnoc_d / orbitSnoc_m (m r x s) in M using K.1, (kp_pair_l K) :=
  ⟪(∀ i y, rd_entry0_sat_l(i, y, s) ↔
      rd_entry0_sat_l(i, y, r) ∨
        (Formula.satisfies_extensionalEq_iff_eq(i, m) ∧
          Formula.satisfies_extensionalEq_iff_eq(y, x))) ∧
    Formula.satisfies_isRelation_iff(s)⟫

/-- Single guarded recursion step for the internal orbit-word family `F ↦ g`. -/
set_predicate OrbitStep_d / orbitStep_m (ω X p S F g) in M using K.1, (kp_pair_l K) :=
  ⟪∃ n, Formula.satisfies_isDomain_iff(n, F) ∧
    ((n ∈ ω ∧ Formula.satisfies_isEmpty_iff(n) ∧
        fn0_sat_l(X, S, g) ∧
        ∀ x s, rd_entry0_sat_l(x, s, g) ↔
          x ∈ X ∧ Formula.satisfies_isEmpty_iff(s)) ∨
     (n ∈ ω ∧ ∃ m prev Xm, Formula.satisfies_isSuccessor_iff(n, m) ∧
        rd_entry0_sat_l(m, prev, F) ∧
        (∀ w, w ∈ Xm ↔ fn0_sat_l(m, X, w)) ∧
        fn0_sat_l(X, Xm, prev) ∧
        fn0_sat_l(X, S, g) ∧
        ∀ x s, rd_entry0_sat_l(x, s, g) ↔
          x ∈ X ∧ ∃ y r,
            rd_entry0_sat_l(x, y, p) ∧
            rd_entry0_sat_l(y, r, prev) ∧
            ((∀ i z, rd_entry0_sat_l(i, z, s) ↔
                rd_entry0_sat_l(i, z, r) ∨
                  (Formula.satisfies_extensionalEq_iff_eq(i, m) ∧
                    Formula.satisfies_extensionalEq_iff_eq(z, x))) ∧
              Formula.satisfies_isRelation_iff(s))) ∨
     (((¬ n ∈ ω) ∨
       ((¬ Formula.satisfies_isEmpty_iff(n)) ∧
        (¬ ∃ m prev Xm, Formula.satisfies_isSuccessor_iff(n, m) ∧
          rd_entry0_sat_l(m, prev, F) ∧
          (∀ w, w ∈ Xm ↔ fn0_sat_l(m, X, w)) ∧
          fn0_sat_l(X, Xm, prev)))) ∧
      Formula.satisfies_isEmpty_iff(g)))⟫

/-- First-order predicate asserting that `g` is the internal orbit map `X → X^n`
stored at index `n` in the coded family `W`. -/
set_predicate IsOrbitSlice_d / isOrbitSlice_m (X W n g) in M using K.1, (kp_pair_l K) :=
  ⟪rd_entry0_sat_l(n, g, W) ∧
    ∃ Xn, (∀ w, w ∈ Xn ↔ fn0_sat_l(n, X, w)) ∧ fn0_sat_l(X, Xn, g)⟫

end Predicates

section Construction

/-- Helper: an empty function graph belongs to `Fn0_d e X emp` when `e` is empty. -/
private theorem empty_fn0 {e X emp : M.Domain}
    (he : ∀ i, ¬ M.mem i e) (hemp : ∀ z, ¬ M.mem z emp) :
    Fn0_d e X emp :=
  ⟨fun q hq => (hemp q hq).elim,
   fun i hi => (he i hi).elim,
   fun i hi => (he i hi).elim⟩

variable (Z : M.Models ZF)
include Z
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- Helper: extensional equality of two `OrbitSnoc_d` outputs with the same inputs. -/
private theorem orbit_snoc_unique {m r x s₁ s₂ : M.Domain}
    (h₁ : OrbitSnoc_d (ZF.modelsKP Z) m r x s₁)
    (h₂ : OrbitSnoc_d (ZF.modelsKP Z) m r x s₂) : s₁ = s₂ :=
  Structure.IsSetRelation.eq_of_pairMember_iff Z.1 (𝕀 := I) h₁.2 h₂.2
    (fun i y => (h₁.1 i y).trans (h₂.1 i y).symm)

/-- Helper: two `Fn0_d` graphs with the same domain and pointwise values are equal. -/
private theorem fn0_ext {A B g₁ g₂ : M.Domain}
    (h₁ : Fn0_d A B g₁) (h₂ : Fn0_d A B g₂)
    (same : ∀ x y, Rd_entry_d x y g₁ ↔ Rd_entry_d x y g₂) : g₁ = g₂ :=
  Structure.IsSetRelation.eq_of_pairMember_iff Z.1 (𝕀 := I)
    (fn0_function_l (ZF.modelsKP Z) h₁).1.1
    (fn0_function_l (ZF.modelsKP Z) h₂).1.1
    same

/-- For any finite word `r : m → X` and element `x ∈ X`, there exists a unique
internal function graph `s = r ∪ {(m, x)} : (m+1) → X` inside the ambient
finite-word space `S`. -/
theorem orbit_snoc_exists
    {ω X S m n r x : M.Domain}
    (_hw : M.IsOmega ω) (space : Fseq_space_d I ω X S)
    (hm : M.mem m ω) (hn : M.mem n ω) (succ : M.SuccessorOf n m)
    (hr : Fn0_d m X r) (hx : M.mem x X) :
    ∃ s, M.mem s S ∧ Fn0_d n X s ∧ OrbitSnoc_d (ZF.modelsKP Z) m r x s := by
  let kp := ZF.modelsKP Z
  obtain ⟨pair, hpair⟩ := I.total m x
  obtain ⟨sing, hsing⟩ := KP.exists_singleton kp pair
  obtain ⟨s, hs⟩ := KP.exists_unionOfTwo kp r sing
  have nm_self : ¬ M.mem m m := KP.mem_irrefl_d kp m
  have hrel : Structure.IsSetRelation I s := by
    intro z hz
    rcases (hs z).mp hz with hzr | hzs
    · exact (fn0_function_l kp hr).1.1 z hzr
    · exact ⟨m, x, (hsing z).mp hzs ▸ hpair⟩
  have hsnoc : OrbitSnoc_d kp m r x s := by
    refine ⟨fun i y => ?_, hrel⟩
    constructor
    · rintro ⟨q, hq, hqs⟩
      rcases (hs q).mp hqs with hqr | hqsing
      · exact Or.inl ⟨q, hq, hqr⟩
      · have qeq : q = pair := (hsing q).mp hqsing
        have ⟨im, yx⟩ := I.injective (qeq ▸ hq) hpair
        exact Or.inr ⟨im, yx⟩
    · rintro (⟨q, hq, hqr⟩ | ⟨rfl, rfl⟩)
      · exact ⟨q, hq, (hs q).mpr (Or.inl hqr)⟩
      · exact ⟨pair, hpair, (hs pair).mpr (Or.inr ((hsing pair).mpr rfl))⟩
  have hfn : Fn0_d n X s := by
    refine ⟨?_, ?_, ?_⟩
    · intro q hq
      obtain ⟨i, y, hiq⟩ := hrel q hq
      rcases (hsnoc.1 i y).mp ⟨q, hiq, hq⟩ with hiy | ⟨him, hyx⟩
      · exact ⟨i, (succ i).mpr (Or.inl (hr.bound_l hiy).1),
               y, (hr.bound_l hiy).2, hiq⟩
      · exact ⟨m, (succ m).mpr (Or.inr (fun _ => Iff.rfl)), x, hx,
               (him ▸ hyx ▸ hiq)⟩
    · intro i hi
      rcases (succ i).mp hi with him | heq
      · obtain ⟨y, hy, hiy⟩ := hr.2.1 i him
        exact ⟨y, hy, (hsnoc.1 i y).mpr (Or.inl hiy)⟩
      · have him : i = m := Z.1.eq_of_same_members i m heq
        subst i
        exact ⟨x, hx, (hsnoc.1 m x).mpr (Or.inr ⟨rfl, rfl⟩)⟩
    · intro i hi y hy z hz hiy hiz
      rcases (succ i).mp hi with him | heq
      · have ne : i ≠ m := fun h => nm_self (h ▸ him)
        have ry := ((hsnoc.1 i y).mp hiy).resolve_right (fun h => ne h.1)
        have rz := ((hsnoc.1 i z).mp hiz).resolve_right (fun h => ne h.1)
        exact hr.2.2 i him y hy z hz ry rz
      · have him : i = m := Z.1.eq_of_same_members i m heq
        subst i
        have ey := ((hsnoc.1 m y).mp hiy).resolve_left (fun h => nm_self (hr.bound_l h).1)
        have ez := ((hsnoc.1 m z).mp hiz).resolve_left (fun h => nm_self (hr.bound_l h).1)
        exact ey.2.trans ez.2.symm
  have hsS : M.mem s S := (space s).mpr ⟨n, hn, fn0_function_l kp hfn⟩
  exact ⟨s, hsS, hfn, hsnoc⟩

/-- Existence of the single internally coded function graph `W` with domain `ω`
such that for every internal `n ∈ ω`, `W(n)` is the internal orbit-word map
`x ↦ (p^(n-1)(x), ..., p(x), x)` from `X` into the internal word space `X^n`. -/
theorem internal_orbit_family_exists
    {ω X p : M.Domain}
    (hw : M.IsOmega ω)
    (hp : Fn0_d X X p) :
    ∃ S W,
      Fseq_space_d I ω X S ∧
      M.IsSequenceOfLength I W ω ∧
      (∀ n, M.mem n ω → ∃ g, IsOrbitSlice_d X W n g) ∧
      (∀ e g, (∀ i, ¬ M.mem i e) → Rd_entry_d e g W →
        ∀ x s, Rd_entry_d x s g ↔ M.mem x X ∧ ∀ i, ¬ M.mem i s) ∧
      (∀ m n gm gn, M.mem m ω → M.mem n ω → M.SuccessorOf n m →
        Rd_entry_d m gm W → Rd_entry_d n gn W →
        ∀ x s, Rd_entry_d x s gn ↔
          M.mem x X ∧ ∃ y r,
            Rd_entry_d x y p ∧
            Rd_entry_d y r gm ∧
            OrbitSnoc_d (ZF.modelsKP Z) m r x s) := by
  let kp := ZF.modelsKP Z
  have ow : M.IsOrdinal ω := hw.isOrdinal kp
  obtain ⟨S, space⟩ := ZF.fseq_space_exists_l I Z hw X
  obtain ⟨emp, hemp⟩ := KP.exists_empty kp
  let ρ : Env M 4 := ⟨fun i => [ω, X, p, S].get i, fun _ => X⟩
  let φ : BinarySchema 4 := {
    code := closedₛ orbitStep_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 1) .newest }
  have sat F g : φ.denote ρ F g ↔ OrbitStep_d kp ω X p S F g :=
    readₛ orbitStep_sat_l kp ..
  -- Show `φ.denote ρ` is a total, single-valued class function on all transfinite sequences.
  have functional : M.IsClassFunctionOnTransfiniteSequences I (φ.denote ρ) := by
    intro F hF
    obtain ⟨n, _hnOrd, hFfn, hFdom⟩ := hF
    by_cases hvalid0 : M.mem n ω ∧ ∀ i, ¬ M.mem i n
    · obtain ⟨hnω, h0⟩ := hvalid0
      have emp_in_S : M.mem emp S :=
        (space emp).mpr ⟨n, hnω, fn0_function_l kp (empty_fn0 h0 (fun z => hemp z))⟩
      obtainₛ g, hgn, graph := ⟪x ∈ X ↦ s ∈ S | ∀ i, i ∉ s⟫ using I
      · intro _ _
        exact ⟨emp, fun i => hemp i⟩
      · intro _ _ s₁ s₂ h₁ h₂
        exact Z.1.eq_of_same_members s₁ s₂ fun i =>
          ⟨fun hi => (h₁ i hi).elim, fun hi => (h₂ i hi).elim⟩
      · intro _ s _ hs0
        have : s = emp := Z.1.eq_of_same_members s emp fun i =>
          ⟨fun hi => (hs0 i hi).elim, fun hi => (hemp i hi).elim⟩
        exact this ▸ emp_in_S
      have gf0 : Fn0_d X S g := fn0_of_function_l kp hgn
      refine ⟨g, (sat F g).mpr ⟨n, hFdom, Or.inl ⟨hnω, h0, gf0, graph⟩⟩, ?_⟩
      intro other hother
      obtain ⟨n', hn', hcases⟩ := (sat F other).mp hother
      have eq : n' = n := hn'.eq Z.1 hFdom
      subst n'
      rcases hcases with ⟨_, _, hf', hg'⟩ | ⟨_, m, _, _, sm, _⟩ | ⟨hbad, _⟩
      · exact fn0_ext Z hf' gf0 (fun x s => (hg' x s).trans (graph x s).symm)
      · exact (h0 m sm.predecessor_mem).elim
      · rcases hbad with hnotω | ⟨hne, _⟩
        · exact (hnotω hnω).elim
        · exact (hne h0).elim
    · by_cases hvalidS : M.mem n ω ∧ ∃ m prev Xm,
          M.SuccessorOf n m ∧ Rd_entry_d m prev F ∧
          Rq_words_d m X Xm ∧ Fn0_d X Xm prev
      · obtain ⟨hnω, m, prev, Xm, sm, hprev, hXm, hprev_fn⟩ := hvalidS
        have hmω : M.mem m ω := hw.transitive kp n hnω m sm.predecessor_mem
        have hnot0 : ¬ ∀ i, ¬ M.mem i n := fun h0 => h0 m sm.predecessor_mem
        obtainₛ g, hgn, graph :=
          ⟪x ∈ X ↦ s ∈ S | ∃ y r,
            rd_entry0_sat_l(x, y, p) ∧
            rd_entry0_sat_l(y, r, prev) ∧
            orbitSnoc_sat_l(m, r, x, s)⟫ using I
        · intro x hx
          obtain ⟨y, hyX, hxy⟩ := hp.2.1 x hx
          obtain ⟨r, hrXm, hyr⟩ := hprev_fn.2.1 y hyX
          have hr_fn : Fn0_d m X r := (hXm r).mp hrXm
          obtain ⟨s, hsS, _, hsnoc⟩ := orbit_snoc_exists Z hw space hmω hnω sm hr_fn hx
          exact ⟨s, y, r, hxy, hyr, hsnoc⟩
        · intro x _ s₁ s₂ ⟨y₁, r₁, hxy₁, hyr₁, hsnoc₁⟩ ⟨y₂, r₂, hxy₂, hyr₂, hsnoc₂⟩
          have yeq : y₁ = y₂ := unique_edge hp hxy₁ hxy₂
          have req : r₁ = r₂ := unique_edge hprev_fn (yeq ▸ hyr₁) hyr₂
          exact orbit_snoc_unique Z hsnoc₁ (req ▸ hsnoc₂)
        · intro x s hx ⟨y, r, _, hyr, hsnoc⟩
          have hr_fn : Fn0_d m X r := (hXm r).mp (hprev_fn.bound_l hyr).2
          obtain ⟨s', hs'S, _, hsnoc'⟩ := orbit_snoc_exists Z hw space hmω hnω sm hr_fn hx
          have seq : s = s' := orbit_snoc_unique Z hsnoc hsnoc'
          exact seq ▸ hs'S
        have gf0 : Fn0_d X S g := fn0_of_function_l kp hgn
        refine ⟨g, (sat F g).mpr
          ⟨n, hFdom, Or.inr (Or.inl ⟨hnω, m, prev, Xm, sm, hprev, hXm, hprev_fn, gf0, graph⟩)⟩, ?_⟩
        intro other hother
        obtain ⟨n', hn', hcases⟩ := (sat F other).mp hother
        have eq : n' = n := hn'.eq Z.1 hFdom
        subst n'
        rcases hcases with ⟨_, h0, _⟩ | ⟨_, m', prev', Xm', sm', hprev', _, _, hf', hg'⟩ | ⟨hbad, _⟩
        · exact (hnot0 h0).elim
        · have meq : m' = m := (sm.predecessor_eq Z.1 (ow.mem hmω) sm').symm
          subst m'
          have peq : prev' = prev := hFfn.2 m prev' prev hprev' hprev
          subst prev'
          exact fn0_ext Z hf' gf0 (fun x s => (hg' x s).trans (graph x s).symm)
        · rcases hbad with hnotω | ⟨_, hnoS⟩
          · exact (hnotω hnω).elim
          · exact (hnoS ⟨m, prev, Xm, sm, hprev, hXm, hprev_fn⟩).elim
      · have hguard : ¬ M.mem n ω ∨
            ((¬ ∀ i, ¬ M.mem i n) ∧
              ¬ ∃ m prev Xm, M.SuccessorOf n m ∧ Rd_entry_d m prev F ∧
                Rq_words_d m X Xm ∧ Fn0_d X Xm prev) := by
          by_cases hnω : M.mem n ω
          · refine Or.inr ⟨?_, ?_⟩
            · intro h0; exact hvalid0 ⟨hnω, h0⟩
            · intro hex; exact hvalidS ⟨hnω, hex⟩
          · exact Or.inl hnω
        refine ⟨emp, (sat F emp).mpr ⟨n, hFdom, Or.inr (Or.inr ⟨hguard, hemp⟩)⟩, ?_⟩
        intro other hother
        obtain ⟨n', hn', hcases⟩ := (sat F other).mp hother
        have eq : n' = n := hn'.eq Z.1 hFdom
        subst n'
        rcases hcases with ⟨hnω, h0, _⟩ | ⟨hnω, m, prev, Xm, sm, hprev, hXm, hprev_fn, _⟩ | ⟨_, ho⟩
        · exact (hvalid0 ⟨hnω, h0⟩).elim
        · exact (hvalidS ⟨hnω, m, prev, Xm, sm, hprev, hXm, hprev_fn⟩).elim
        · exact Z.1.eq_of_same_members other emp fun z =>
            ⟨fun h => (ho z h).elim, fun h => (hemp z h).elim⟩
  -- Invoke internal ZF transfinite recursion over `ω`.
  obtain ⟨W, hrec⟩ := ZF.recursiveSequence_exists Z I ρ φ functional ow
  -- Internal `ω`-induction: for every `n ∈ ω`, `W(n)` maps `X` into the word space `X^n`.
  have hslice : ∀ n, M.mem n ω → ∃ g, IsOrbitSlice_d X W n g := by
    apply hw.induction (fun n => ∃ g, IsOrbitSlice_d X W n g)
    · obtainₛ A', hA' := ⟪n ∈ ω | ∃ g, isOrbitSlice_sat_l(X, W, n, g)⟫
      exact ⟨A', hA'⟩
    · intro e he
      have heω : M.mem e ω := by
        obtain ⟨z, hz, zw⟩ := hw.1.1
        exact (Z.1.eq_of_same_members z e fun k => iff_of_false (hz k) (he k)) ▸ zw
      obtain ⟨g, hge⟩ := (hrec.1.2.2 e).mp heω
      obtain ⟨cut, hcut, step⟩ := hrec.2 e heω g hge
      obtain ⟨n', hn', hcases⟩ := (sat cut g).mp step
      have eq : n' = e := Z.1.eq_of_same_members n' e fun k =>
        ⟨fun hk => by
           obtain ⟨v, hkv⟩ := (hn' k).mp hk
           exact ((hcut.2 k v).mp hkv).1,
         fun hk => (he k hk).elim⟩
      subst n'
      rcases hcases with ⟨_, _, hgS, hgraph⟩ | ⟨_, m, _, _, sm, _⟩ | ⟨hbad, _⟩
      · obtain ⟨X0, hX0⟩ := ZF.exists_functionSpace Z I e X
        have words0 : Rq_words_d e X X0 := (rq_words_l Z).mpr hX0
        have hg0 : Fn0_d X X0 g := by
          refine ⟨?_, ?_, ?_⟩
          · intro q hq
            obtain ⟨x, s, hxq⟩ := (fn0_function_l kp hgS).1.1 q hq
            obtain ⟨hxX, hs0⟩ := (hgraph x s).mp ⟨q, hxq, hq⟩
            have hsX0 : M.mem s X0 := (words0 s).mpr (empty_fn0 he hs0)
            exact ⟨x, hxX, s, hsX0, hxq⟩
          · intro x hx
            obtain ⟨s, _, hxs⟩ := hgS.2.1 x hx
            have hs0 : ∀ i, ¬ M.mem i s := ((hgraph x s).mp hxs).2
            exact ⟨s, (words0 s).mpr (empty_fn0 he hs0), hxs⟩
          · intro x hx s₁ _ s₂ _ hx₁ hx₂
            exact hgS.2.2 x hx s₁ (hgS.bound_l hx₁).2 s₂ (hgS.bound_l hx₂).2 hx₁ hx₂
        exact ⟨g, hge, X0, words0, hg0⟩
      · exact (he m sm.predecessor_mem).elim
      · rcases hbad with hnotω | ⟨hne, _⟩
        · exact (hnotω heω).elim
        · exact (hne he).elim
    · intro m hmω ih n sm
      obtain ⟨n', sm', hn'ω⟩ := hw.1.2 m hmω
      have hnω : M.mem n ω := sm.eq Z.1 sm' ▸ hn'ω
      obtain ⟨gm, hgm_edge, Xm, hXm, hgm_fn⟩ := ih
      obtain ⟨gn, hgn_edge⟩ := (hrec.1.2.2 n).mp hnω
      obtain ⟨cut, hcut, step⟩ := hrec.2 n hnω gn hgn_edge
      have hgm_cut : Rd_entry_d m gm cut :=
        (hcut.2 m gm).mpr ⟨sm.predecessor_mem, hgm_edge⟩
      obtain ⟨n'', hn'', hcases⟩ := (sat cut gn).mp step
      have cut_dom : Structure.IsDomainOf I n cut := fun k => by
        constructor
        · intro hk
          have hkω : M.mem k ω := hw.transitive kp n hnω k hk
          obtain ⟨v, hkv⟩ := (hrec.1.2.2 k).mp hkω
          exact ⟨v, (hcut.2 k v).mpr ⟨hk, hkv⟩⟩
        · rintro ⟨v, hkv⟩
          exact ((hcut.2 k v).mp hkv).1
      have eq : n'' = n := hn''.eq Z.1 cut_dom
      subst n''
      rcases hcases with ⟨_, h0, _⟩ | ⟨_, m', prev, _, sm'', hprev, _, _, hgnS, hgraph⟩ | ⟨hbad, _⟩
      · exact (h0 m sm.predecessor_mem).elim
      · have meq : m' = m := (sm.predecessor_eq Z.1 (ow.mem hmω) sm'').symm
        subst m'
        have peq : prev = gm :=
          hrec.1.2.1.2 m prev gm ((hcut.2 m prev).mp hprev).2 ((hcut.2 m gm).mp hgm_cut).2
        subst prev
        obtain ⟨Xn, hXn⟩ := ZF.exists_functionSpace Z I n X
        have wordsn : Rq_words_d n X Xn := (rq_words_l Z).mpr hXn
        have hgn_fn : Fn0_d X Xn gn := by
          refine ⟨?_, ?_, ?_⟩
          · intro q hq
            obtain ⟨x, s, hxq⟩ := (fn0_function_l kp hgnS).1.1 q hq
            obtain ⟨hxX, y, r, _, hyr, hsnoc⟩ := (hgraph x s).mp ⟨q, hxq, hq⟩
            have hr_fn : Fn0_d m X r := (hXm r).mp (hgm_fn.bound_l hyr).2
            obtain ⟨s', _, hs'_fn, hsnoc'⟩ := orbit_snoc_exists Z hw space hmω hnω sm hr_fn hxX
            have seq : s = s' := orbit_snoc_unique Z hsnoc hsnoc'
            exact ⟨x, hxX, s, (wordsn s).mpr (seq ▸ hs'_fn), hxq⟩
          · intro x hx
            obtain ⟨s, _, hxs⟩ := hgnS.2.1 x hx
            obtain ⟨_, y, r, _, hyr, hsnoc⟩ := (hgraph x s).mp hxs
            have hr_fn : Fn0_d m X r := (hXm r).mp (hgm_fn.bound_l hyr).2
            obtain ⟨s', _, hs'_fn, hsnoc'⟩ := orbit_snoc_exists Z hw space hmω hnω sm hr_fn hx
            have seq : s = s' := orbit_snoc_unique Z hsnoc hsnoc'
            exact ⟨s, (wordsn s).mpr (seq ▸ hs'_fn), hxs⟩
          · intro x hx s₁ _ s₂ _ hx₁ hx₂
            exact hgnS.2.2 x hx s₁ (hgnS.bound_l hx₁).2 s₂ (hgnS.bound_l hx₂).2 hx₁ hx₂
        exact ⟨gn, hgn_edge, Xn, wordsn, hgn_fn⟩
      · rcases hbad with hnotω | ⟨_, hnoS⟩
        · exact (hnotω hnω).elim
        · exact (hnoS ⟨m, gm, Xm, sm, hgm_cut, hXm, hgm_fn⟩).elim
  -- Extract the exact base and successor graph equations directly from `hrec.2`.
  have hbaseLaw : ∀ e g, (∀ i, ¬ M.mem i e) → Rd_entry_d e g W →
      ∀ x s, Rd_entry_d x s g ↔ M.mem x X ∧ ∀ i, ¬ M.mem i s := by
    intro e g he hge
    have heω : M.mem e ω := by
      obtain ⟨z, hz, zw⟩ := hw.1.1
      exact (Z.1.eq_of_same_members z e fun k => iff_of_false (hz k) (he k)) ▸ zw
    obtain ⟨cut, hcut, step⟩ := hrec.2 e heω g hge
    obtain ⟨n', hn', hcases⟩ := (sat cut g).mp step
    have eq : n' = e := Z.1.eq_of_same_members n' e fun k =>
      ⟨fun hk => by
         obtain ⟨v, hkv⟩ := (hn' k).mp hk
         exact ((hcut.2 k v).mp hkv).1,
       fun hk => (he k hk).elim⟩
    subst n'
    rcases hcases with ⟨_, _, _, hgraph⟩ | ⟨_, m, _, _, sm, _⟩ | ⟨hbad, _⟩
    · exact hgraph
    · exact (he m sm.predecessor_mem).elim
    · rcases hbad with hnotω | ⟨hne, _⟩
      · exact (hnotω heω).elim
      · exact (hne he).elim
  have hstepLaw : ∀ m n gm gn, M.mem m ω → M.mem n ω → M.SuccessorOf n m →
      Rd_entry_d m gm W → Rd_entry_d n gn W →
      ∀ x s, Rd_entry_d x s gn ↔
        M.mem x X ∧ ∃ y r,
          Rd_entry_d x y p ∧
          Rd_entry_d y r gm ∧
          OrbitSnoc_d kp m r x s := by
    intro m n gm gn hmω hnω sm hgm_edge hgn_edge
    obtain ⟨gm', hgm'_edge, Xm, hXm, hgm'_fn⟩ := hslice m hmω
    have gmeq : gm' = gm := hrec.1.2.1.2 m gm' gm hgm'_edge hgm_edge
    subst gm'
    obtain ⟨cut, hcut, step⟩ := hrec.2 n hnω gn hgn_edge
    have hgm_cut : Rd_entry_d m gm cut :=
      (hcut.2 m gm).mpr ⟨sm.predecessor_mem, hgm_edge⟩
    obtain ⟨n', hn', hcases⟩ := (sat cut gn).mp step
    have cut_dom : Structure.IsDomainOf I n cut := fun k => by
      constructor
      · intro hk
        have hkω : M.mem k ω := hw.transitive kp n hnω k hk
        obtain ⟨v, hkv⟩ := (hrec.1.2.2 k).mp hkω
        exact ⟨v, (hcut.2 k v).mpr ⟨hk, hkv⟩⟩
      · rintro ⟨v, hkv⟩
        exact ((hcut.2 k v).mp hkv).1
    have eq : n' = n := hn'.eq Z.1 cut_dom
    subst n'
    rcases hcases with ⟨_, h0, _⟩ | ⟨_, m', prev, _, sm', hprev, _, _, _, hgraph⟩ | ⟨hbad, _⟩
    · exact (h0 m sm.predecessor_mem).elim
    · have meq : m' = m := (sm.predecessor_eq Z.1 (ow.mem hmω) sm').symm
      subst m'
      have peq : prev = gm :=
        hrec.1.2.1.2 m prev gm ((hcut.2 m prev).mp hprev).2 ((hcut.2 m gm).mp hgm_cut).2
      subst prev
      exact hgraph
    · rcases hbad with hnotω | ⟨_, hnoS⟩
      · exact (hnotω hnω).elim
      · exact (hnoS ⟨m, gm, Xm, sm, hgm_cut, hXm, hgm'_fn⟩).elim
  exact ⟨S, W, space, hrec.1, hslice, hbaseLaw, hstepLaw⟩

/-- Pointwise internal prefix-restriction identity:
for every internal `n = m + 1 ∈ ω` and every `x ∈ X`,
restricting `orbit_n(x)` to `m` yields `orbit_m(p(x))`. -/
theorem internal_orbit_prefix_eq
    {X p gm gn t m n Xm Xn : M.Domain}
    (short : Rq_words_d m X Xm) (long : Rq_words_d n X Xn)
    (hgm : Fn0_d X Xm gm)
    (prefixLaw : ∀ a b, Rd_entry_d a b t ↔
      M.mem a Xn ∧ M.mem b Xm ∧ M.MemberSubset b a)
    (stepLaw : ∀ x s, Rd_entry_d x s gn ↔
      M.mem x X ∧ ∃ y r,
        Rd_entry_d x y p ∧
        Rd_entry_d y r gm ∧
        OrbitSnoc_d (ZF.modelsKP Z) m r x s) :
    ∀ x r s,
      Rd_entry_d x s gn →
      Rd_entry_d s r t →
      ∃ y, Rd_entry_d x y p ∧ Rd_entry_d y r gm := by
  let kp := ZF.modelsKP Z
  intro x r s hxs hsr
  obtain ⟨_, y, r', hxy, hyr', hsnoc⟩ := (stepLaw x s).mp hxs
  obtain ⟨hsXn, hrXm, hrs⟩ := (prefixLaw s r).mp hsr
  have hr'_fn : Fn0_d m X r' := (short r').mp (hgm.bound_l hyr').2
  have hr_fn : Fn0_d m X r := (short r).mp hrXm
  have hs_fn : Fn0_d n X s := (long s).mp hsXn
  have heq : r = r' := by
    apply Z.1.eq_of_same_members
    intro q
    constructor
    · intro hq
      obtain ⟨i, z, hiq⟩ := (fn0_function_l kp hr_fn).1.1 q hq
      have him : M.mem i m := (hr_fn.bound_l ⟨q, hiq, hq⟩).1
      obtain ⟨z', _, hiz'⟩ := hr'_fn.2.1 i him
      have hs_iz : Rd_entry_d i z s := ⟨q, hiq, hrs q hq⟩
      have hs_iz' : Rd_entry_d i z' s := (hsnoc.1 i z').mpr (Or.inl hiz')
      have zz' : z = z' := unique_edge hs_fn hs_iz hs_iz'
      obtain ⟨q', hq'i, hq'r'⟩ := hiz'
      have qq' : q = q' := I.unique hiq (zz' ▸ hq'i)
      exact qq' ▸ hq'r'
    · intro hq
      obtain ⟨i, z, hiq⟩ := (fn0_function_l kp hr'_fn).1.1 q hq
      have him : M.mem i m := (hr'_fn.bound_l ⟨q, hiq, hq⟩).1
      obtain ⟨z', _, hiz'⟩ := hr_fn.2.1 i him
      have hs_iz : Rd_entry_d i z s := (hsnoc.1 i z).mpr (Or.inl ⟨q, hiq, hq⟩)
      obtain ⟨q', hq'i, hq'r⟩ := hiz'
      have hs_iz' : Rd_entry_d i z' s := ⟨q', hq'i, hrs q' hq'r⟩
      have zz' : z = z' := unique_edge hs_fn hs_iz hs_iz'
      have qq' : q = q' := I.unique hiq (zz' ▸ hq'i)
      exact qq' ▸ hq'r
  exact ⟨y, hxy, heq ▸ hyr'⟩

/-- Main Track 2 pushforward identity:
for every internal `n = m + 1 ∈ ω` and any maximal filter `μ` on `X`,
  `prefix_* (orbitMap_{n,*} μ) = orbitMap_{m,*} (p_* μ)`
in the exact form of `Ed_push_d` and `Rq_project_at_d`. -/
theorem internal_orbit_measure_prefix_ed_push
    {X p gm gn t m n Xm Xn μ μ₁ νm νn : M.Domain}
    (short : Rq_words_d m X Xm) (long : Rq_words_d n X Xn)
    (hp : Fn0_d X X p)
    (hgm : Fn0_d X Xm gm)
    (hgn : Fn0_d X Xn gn)
    (ht : Fn0_d Xn Xm t)
    (prefixLaw : ∀ a b, Rd_entry_d a b t ↔
      M.mem a Xn ∧ M.mem b Xm ∧ M.MemberSubset b a)
    (stepLaw : ∀ x s, Rd_entry_d x s gn ↔
      M.mem x X ∧ ∃ y r,
        Rd_entry_d x y p ∧
        Rd_entry_d y r gm ∧
        OrbitSnoc_d (ZF.modelsKP Z) m r x s)
    (hpush_p : Ed_push_d X X μ p μ₁)
    (hpush_m : Ed_push_d X Xm μ₁ gm νm)
    (hpush_n : Ed_push_d X Xn μ gn νn) :
    Ed_push_d Xn Xm νn t νm := by
  intro A
  constructor
  · intro hA
    obtain ⟨hAXm, B₁, hB₁, hpull_m⟩ := (hpush_m A).mp hA
    obtain ⟨_, B, hB, hpull_p⟩ := (hpush_p B₁).mp hB₁
    obtain ⟨E, hpull_t⟩ := ed_pull_l Z Xn t A
    obtain ⟨C, hpull_n⟩ := ed_pull_l Z X gn E
    have hEXn : M.MemberSubset E Xn := fun s hs => ((hpull_t s).mp hs).1
    have hBC : ∀ x, M.mem x B ↔ M.mem x C := by
      intro x
      constructor
      · intro hx
        obtain ⟨hxX, y, hyB₁, hxy⟩ := (hpull_p x).mp hx
        obtain ⟨_, r, hrA, hyr⟩ := (hpull_m y).mp hyB₁
        obtain ⟨s, hsXn, hxs⟩ := hgn.2.1 x hxX
        obtain ⟨r', _, hsr'⟩ := ht.2.1 s hsXn
        obtain ⟨y', hxy', hy'r'⟩ :=
          internal_orbit_prefix_eq Z short long hgm prefixLaw stepLaw x r' s hxs hsr'
        have yy' : y' = y := unique_edge hp hxy' hxy
        have rr' : r' = r := unique_edge hgm (yy' ▸ hy'r') hyr
        exact (hpull_n x).mpr ⟨hxX, s, (hpull_t s).mpr ⟨hsXn, r, hrA, rr' ▸ hsr'⟩, hxs⟩
      · intro hx
        obtain ⟨hxX, s, hsE, hxs⟩ := (hpull_n x).mp hx
        obtain ⟨_, r, hrA, hsr⟩ := (hpull_t s).mp hsE
        obtain ⟨y, hxy, hyr⟩ :=
          internal_orbit_prefix_eq Z short long hgm prefixLaw stepLaw x r s hxs hsr
        exact (hpull_p x).mpr
          ⟨hxX, y, (hpull_m y).mpr ⟨(hp.bound_l hxy).2, r, hrA, hyr⟩, hxy⟩
    have hC : M.mem C μ := Z.1.eq_of_same_members B C hBC ▸ hB
    exact ⟨hAXm, E, (hpush_n E).mpr ⟨hEXn, C, hC, hpull_n⟩, hpull_t⟩
  · rintro ⟨hAXm, E, hE, hpull_t⟩
    obtain ⟨_, C, hC, hpull_n⟩ := (hpush_n E).mp hE
    obtain ⟨B₁, hpull_m⟩ := ed_pull_l Z X gm A
    obtain ⟨B, hpull_p⟩ := ed_pull_l Z X p B₁
    have hBC : ∀ x, M.mem x C ↔ M.mem x B := by
      intro x
      constructor
      · intro hx
        obtain ⟨hxX, s, hsE, hxs⟩ := (hpull_n x).mp hx
        obtain ⟨_, r, hrA, hsr⟩ := (hpull_t s).mp hsE
        obtain ⟨y, hxy, hyr⟩ :=
          internal_orbit_prefix_eq Z short long hgm prefixLaw stepLaw x r s hxs hsr
        exact (hpull_p x).mpr
          ⟨hxX, y, (hpull_m y).mpr ⟨(hp.bound_l hxy).2, r, hrA, hyr⟩, hxy⟩
      · intro hx
        obtain ⟨hxX, y, hyB₁, hxy⟩ := (hpull_p x).mp hx
        obtain ⟨_, r, hrA, hyr⟩ := (hpull_m y).mp hyB₁
        obtain ⟨s, hsXn, hxs⟩ := hgn.2.1 x hxX
        obtain ⟨r', _, hsr'⟩ := ht.2.1 s hsXn
        obtain ⟨y', hxy', hy'r'⟩ :=
          internal_orbit_prefix_eq Z short long hgm prefixLaw stepLaw x r' s hxs hsr'
        have yy' : y' = y := unique_edge hp hxy' hxy
        have rr' : r' = r := unique_edge hgm (yy' ▸ hy'r') hyr
        exact (hpull_n x).mpr ⟨hxX, s, (hpull_t s).mpr ⟨hsXn, r, hrA, rr' ▸ hsr'⟩, hxs⟩
    have hB : M.mem B μ := Z.1.eq_of_same_members C B hBC ▸ hC
    have hB₁ : M.mem B₁ μ₁ :=
      (hpush_p B₁).mpr ⟨fun y hy => ((hpull_m y).mp hy).1, B, hB, hpull_p⟩
    exact (hpush_m A).mpr ⟨hAXm, B₁, hB₁, hpull_m⟩

/-- Corollary matching `Rq_project_at_d` via `rq_project_iff_push_l`. -/
theorem internal_orbit_measure_prefix_rq_project
    {X p gm gn t m n Xm Xn μ μ₁ νm νn : M.Domain}
    (short : Rq_words_d m X Xm) (long : Rq_words_d n X Xn)
    (hp : Fn0_d X X p)
    (hgm : Fn0_d X Xm gm)
    (hgn : Fn0_d X Xn gn)
    (ht : Fn0_d Xn Xm t)
    (prefixLaw : ∀ a b, Rd_entry_d a b t ↔
      M.mem a Xn ∧ M.mem b Xm ∧ M.MemberSubset b a)
    (stepLaw : ∀ x s, Rd_entry_d x s gn ↔
      M.mem x X ∧ ∃ y r,
        Rd_entry_d x y p ∧
        Rd_entry_d y r gm ∧
        OrbitSnoc_d (ZF.modelsKP Z) m r x s)
    (hνm : FilterZF.IsFilter_d (ℳ := M) Xm νm)
    (hpush_p : Ed_push_d X X μ p μ₁)
    (hpush_m : Ed_push_d X Xm μ₁ gm νm)
    (hpush_n : Ed_push_d X Xn μ gn νn) :
    Rq_project_at_d X m n νm νn := by
  have push : Ed_push_d Xn Xm νn t νm :=
    internal_orbit_measure_prefix_ed_push Z short long hp hgm hgn ht
      prefixLaw stepLaw hpush_p hpush_m hpush_n
  exact (rq_project_iff_push_l Z ((rq_words_l Z).mp short)
    ((rq_words_l Z).mp long) hνm prefixLaw).mpr push

end Construction

end UltimateL.Sealing.Measure
