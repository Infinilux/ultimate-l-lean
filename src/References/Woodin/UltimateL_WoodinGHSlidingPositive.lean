import UltimateL_WoodinGHSlidingQuery

/-! A query arising in a bounded formula or in the positive existential
prefix over a bounded formula has positive finite support.  Primitive
subset and extensional equality are expanded, including the two
quantifier-free counterexample queries that their expansion adds. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Internal
open UltimateL.Intro.Remark44.Bounded

inductive GhPositive : {n : Nat} → Formula 1 n → Prop
  | bounded {n} {p : Formula 1 n} : p.IsDelta0 → GhPositive p
  | existsE {n} {p : Formula 1 (n+1)} : GhPositive p → GhPositive (.existsE p)
  | conj {n} {p q : Formula 1 n} : GhPositive p → GhPositive q → GhPositive (.conj p q)

def GhPositiveQuery {n : Nat} (q : UnarySchema n) : Prop :=
  ∃ (p : Formula 1 (n+1)), p.FreeClosed ∧ GhPositive p ∧
    ∀ (N : Structure.{0}) (ρ : Env N n) y, q.denote ρ y ↔ Formula.satisfies (ρ.push y) p

private noncomputable def pureQ {n : Nat} (p : Formula 1 (n+1)) (c : p.FreeClosed) : UnarySchema n :=
  ⟨closedₛ[pure_raise_closed_l _ (source_core_closed_l p c)] pure_raise_m (source_core_l p)⟩

private theorem pureQ_read {n} (p : Formula 1 (n+1)) (c : p.FreeClosed)
    (M : Structure.{0}) (ρ : Env M n) (y : M.Domain) :
    (pureQ p c).denote ρ y ↔ Formula.satisfies (ρ.push y) p :=
  (UnarySchema.read_open _ (pure_raise_closed_l _ (source_core_closed_l p c)) ρ y).trans
    ((pure_raise_sat_l (source_core_l p) (ρ.push y)).trans (source_core_sat_l p (ρ.push y)))

private theorem pureQ_pos {n} {p : Formula 1 (n+1)} (c : p.FreeClosed) (h : GhPositive p) :
    GhPositiveQuery (pureQ p c) := ⟨p,c,h,pureQ_read p c⟩

private theorem pureQ_neg {n} {p : Formula 1 (n+1)} (c : p.FreeClosed) (h : p.IsDelta0) :
    GhPositiveQuery (pureQ p c).neg := by
  refine ⟨.neg p,c,.bounded (.neg h),?_⟩
  intro M ρ y
  exact (UnarySchema.denote_neg _ _ _).trans
    ((not_congr (pureQ_read p c M ρ y)).trans (Formula.satisfies_neg_iff ..).symm)

set_option maxHeartbeats 1900000 in
private theorem bounded_queries_pos {n} {p : Formula 1 n} (h : p.IsDelta0) (c : p.FreeClosed) :
    ∀ q ∈ ghPureQueries p c, GhPositiveQuery q.2 := by
  induction h with
  | falsum | truth | mem =>
    intro q hq
    simp [ghPureQueries,source_core_l,pure_raise_m,lr_queries_l] at hq
  | @atom n sym stage args =>
    have cargs : ∀ i, (args i).freeSupport = [] := c
    let e : Fin 3 → Term (n+1) := Definitional.Term.liftSubstitution (fun i => args i)
    let t (i : Fin 3) : Term (n+1) := (Term.bound i).bind e
    have closed (i : Fin 3) : (t i).freeSupport = [] := by
      refine Fin.cases (motive := fun j : Fin 3 => (t j).freeSupport = []) rfl ?_ i
      intro j
      simpa only [t,e,Definitional.Term.bind,Definitional.Term.liftSubstitution,fin_cases_succ,
          Definitional.Term.freeSupport_weaken] using cargs j
    intro q hq
    cases sym
    · let b : Formula 1 (n+1) := .iff (.mem (t 0) (t 1)) (.mem (t 0) (t 2))
      have bc : b.FreeClosed := ⟨⟨closed 0,closed 1⟩,⟨closed 0,closed 2⟩⟩
      simp only [ghPureQueries,source_core_l,definitions,Definitional.Formula.bind,pure_raise_m,lr_queries_l] at hq
      have shape : q ∈ [⟨n,(pureQ b bc).neg⟩] := by
        simpa only [pureQ,b,t,e,source_core_l,pure_raise_m,List.nil_append] using hq
      obtain rfl := List.mem_singleton.mp shape
      exact pureQ_neg bc (.iff (.mem _ _) (.mem _ _))
    · let b : Formula 1 (n+1) := .imp (.mem (t 0) (t 1)) (.mem (t 0) (t 2))
      have bc : b.FreeClosed := ⟨⟨closed 0,closed 1⟩,⟨closed 0,closed 2⟩⟩
      simp only [ghPureQueries,source_core_l,definitions,Definitional.Formula.bind,pure_raise_m,lr_queries_l] at hq
      have shape : q ∈ [⟨n,(pureQ b bc).neg⟩] := by
        simpa only [pureQ,b,t,e,source_core_l,pure_raise_m,List.nil_append] using hq
      obtain rfl := List.mem_singleton.mp shape
      exact pureQ_neg bc (.imp (.mem _ _) (.mem _ _))
  | @neg n p _ ih =>
    intro q hq
    apply ih c q
    simpa only [ghPureQueries,source_core_l,pure_raise_m,lr_queries_l] using hq
  | @conj n p p' _ _ ih jh | @disj n p p' _ _ ih jh | @imp n p p' _ _ ih jh | @iff n p p' _ _ ih jh =>
    intro q hq
    have c₀ : p.FreeClosed := c.1
    have c₁ : p'.FreeClosed := c.2
    simp only [ghPureQueries,source_core_l,pure_raise_m,lr_queries_l] at hq
    change q ∈ ghPureQueries p c₀ ++ ghPureQueries p' c₁ at hq
    exact (List.mem_append.mp hq).elim (ih c₀ q) (jh c₁ q)
  | @forallMem n a p hp ih =>
    obtain ⟨ac,pc⟩ := (Formula.forallMem_freeClosed a p).mp c
    let b : Formula 1 (n+1) := .imp (.mem .newest a.weaken) p
    have bc : b.FreeClosed := c
    intro q hq
    simp only [ghPureQueries,Formula.forallMem,source_core_l,pure_raise_m,lr_queries_l,List.nil_append] at hq
    have shape : q ∈ ⟨n,(pureQ b bc).neg⟩ :: ghPureQueries p pc := by
      simpa only [pureQ,b,ghPureQueries,source_core_l,pure_raise_m] using hq
    rcases List.mem_cons.mp shape with rfl|tail
    · exact pureQ_neg bc (.imp (.mem _ _) hp)
    exact ih pc q tail
  | @existsMem n a p hp ih =>
    obtain ⟨ac,pc⟩ := (Formula.existsMem_freeClosed a p).mp c
    let b : Formula 1 (n+1) := .conj (.mem .newest a.weaken) p
    have bc : b.FreeClosed := c
    intro q hq
    simp only [ghPureQueries,Formula.existsMem,source_core_l,pure_raise_m,lr_queries_l,List.nil_append] at hq
    have shape : q ∈ ⟨n,pureQ b bc⟩ :: ghPureQueries p pc := by
      simpa only [pureQ,b,ghPureQueries,source_core_l,pure_raise_m] using hq
    rcases List.mem_cons.mp shape with rfl|tail
    · exact pureQ_pos bc (.bounded (.conj (.mem _ _) hp))
    exact ih pc q tail

theorem gh_positive_queries_pos {n} {p : Formula 1 n} (h : GhPositive p) (c : p.FreeClosed) :
    ∀ q ∈ ghPureQueries p c, GhPositiveQuery q.2 := by
  induction h with
  | bounded h => exact bounded_queries_pos h c
  | @existsE n p h ih =>
    have pc : p.FreeClosed := c
    intro q hq
    simp only [ghPureQueries,source_core_l,pure_raise_m,lr_queries_l] at hq
    change q ∈ ⟨n,pureQ p pc⟩ :: ghPureQueries p pc at hq
    rcases List.mem_cons.mp hq with rfl|tail
    · exact pureQ_pos pc h
    exact ih pc q tail
  | @conj n p p' _ _ ih jh =>
    intro q hq
    have c₀ : p.FreeClosed := c.1
    have c₁ : p'.FreeClosed := c.2
    simp only [ghPureQueries,source_core_l,pure_raise_m,lr_queries_l] at hq
    change q ∈ ghPureQueries p c₀ ++ ghPureQueries p' c₁ at hq
    exact (List.mem_append.mp hq).elim (ih c₀ q) (jh c₁ q)

#print axioms gh_positive_queries_pos
end UltimateL.Intro.RankMarker
