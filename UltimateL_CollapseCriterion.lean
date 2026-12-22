import UltimateL_FiniteMatching

/-! # The §3.7 matching condition as a single finite-table problem

One condition must force that one name gives Γ, the full collection of
universally Baire sets. A finite extension system rooted at that name
and the *actual* Γ of the countable tower suffices, and is necessary.
The characterization does not assume that an arbitrary collapse generic
has the comparison property. It does not construct a system for a
particular stationary tower.
-/
namespace UltimateL.Sealing.FiniteComparison
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.Model.SmallGraph
open UltimateL.Maximality UltimateL.Intro
universe u
section Syntax
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

set_predicate Collection / collection_m (a:1) bound in M using I, Z.1 satisfies collection_sat_l :=
  ⟪∃ w R, baire_sat_l(w,R) ∧ topGamma_sat_l(w,R,a[0])⟫

end Syntax

section Name
variable {M : Structure.{u}} (Z : M.Models ZF) {P U : M.Domain}
    {G : M.Domain → Prop} (ord : Cond_order_d M P U P) (g : Generic_d M P U P G)
local_alias "V" => extension_l M Z P U P G

def NamesGamma (P U p τ : M.Domain) : Prop :=
  Forces_d M P U P collection_m ⟨fun _ => τ,fun _ => τ⟩ p

theorem names_iff {τ : M.Domain} {A : V.Domain} (q : Qval_d M P U P G τ A) :
    (∃ p, G p ∧ NamesGamma (M:=M) P U p τ) ↔
    Collection (preserves_zf_l ord Z g) (fun _ => A) := by
  exact (forcing_truth_l ord Z g collection_m collection_m_freeClosed
    ⟨fun _ => τ,fun _ => τ⟩ ⟨fun _ => A,fun _ => A⟩
    (fun t => by cases t <;> exact q)).trans (collection_sat_l (preserves_zf_l ord Z g) _)

theorem collection_exists : ∃ A : M.Domain, Collection Z (fun _ => A) := by
  obtain ⟨w,hw,_⟩ := KPi.exists_omega_l (ZF.models_kpi_l Z)
  obtain ⟨R,hr⟩ := baire_exists_l (kp_pair_l (ZF.modelsKP Z)) Z hw
  obtain ⟨Γ,top⟩ := topGamma_exists Z w R
  exact ⟨Γ,w,R,hr,top⟩

include Z ord g in
theorem generic_name :
    ∃ p τ, G p ∧ NamesGamma (M:=M) P U p τ ∧ Name_d M P τ := by
  obtain ⟨A,hA⟩ := collection_exists (preserves_zf_l ord Z g)
  obtain ⟨τ,name,q⟩ := value_name_l A
  obtain ⟨p,hp,force⟩ := (names_iff Z ord g q).mpr hA
  exact ⟨p,τ,hp,force,name⟩

end Name

variable (c : Context.{u}) (w : Window c)
local_alias "Z" => ZFC.models_zf_l c.C
local_alias "D" => extension_l c.M Z w.P w.U w.P w.J
local_alias "O" => ct_order_l Z w.carrier w.order
local_alias "ZD" => preserves_zf_l O Z w.generic

/-- No quantifier over collapse generics or collapse extensions. Only
the countable tower extension D is given. The predicate on finite
states need not be decidable or belong to the ground. -/
def CriterionAt (Γ : D.Domain) : Prop :=
  ∃ K P U, Levy Z c.w c.δ K P U ∧
    ∃ p τ, NamesGamma (M:=c.M) P U p τ ∧
      ∃ test : State c.M D → Prop, System P U test ∧ test (p,[(τ,Γ)])

theorem criterion_iff (wf : WellFounded c.M.mem)
    {Γ : D.Domain} (coll : Collection ZD (fun _ => Γ)) :
    CriterionAt c w Γ ↔ ∃ h : Collapse c, SameUB c w wf h := by
  obtain ⟨u,R,hr,top⟩ := coll
  constructor
  · rintro ⟨K,P,U,levy,p,τ,force,test,sys,hs⟩
    obtain ⟨e,onto⟩ := c.count
    have enum : ∃ d : Nat → D.Domain, Function.Surjective d := extension_countable_l Z e onto
    let ord := Levy.poset Z levy
    obtain ⟨G,g,hp,eq⟩ := sys.realize Z wf (Window.wf c w wf) ord c.count enum hs
    obtain ⟨A,q,same⟩ := eq τ Γ List.mem_cons_self
    obtain ⟨v,S,hs,ub⟩ := (names_iff Z ord g q).mp ⟨p,hp,force⟩
    let h : Collapse c := ⟨K,P,U,levy,G,g⟩
    refine ⟨h,fun x => ?_⟩
    rw [represents_iff ZD (Window.wf c w wf) hr top,
      represents_iff (preserves_zf_l ord Z g) (forcing_wf Z wf ord g) hs ub,same]
  · rintro ⟨h,same⟩
    let ord := Levy.poset Z h.levy
    obtain ⟨A,ha⟩ := collection_exists (Collapse.zf c h)
    obtain ⟨τ,_,q⟩ := value_name_l A
    obtain ⟨p,hp,force⟩ := (names_iff Z ord h.generic q).mpr ha
    obtain ⟨v,S,hs,ub⟩ := ha
    refine ⟨h.K,h.P,h.U,h.levy,p,τ,force,_,
      valid_system Z wf (Window.wf c w wf) ord h.generic,hp,?_⟩
    intro σ B mem
    have pair : (σ,B) = (τ,Γ) := List.mem_singleton.mp mem
    cases pair
    refine ⟨A,q,SG_set.ext fun x => ?_⟩
    exact (represents_iff (Collapse.zf c h) (Collapse.wf c wf h) hs ub x).symm.trans
      ((same x).symm.trans (represents_iff ZD (Window.wf c w wf) hr top x))

def FiniteCriterion : Prop :=
  ∀ (c : Context.{u}), WellFounded c.M.mem → ∀ (w : Window c)
    (Γ : (extension_l c.M (ZFC.models_zf_l c.C) w.P w.U w.P w.J).Domain),
    Collection (preserves_zf_l (ct_order_l (ZFC.models_zf_l c.C) w.carrier w.order)
      (ZFC.models_zf_l c.C) w.generic) (fun _ => Γ) → CriterionAt c w Γ

theorem criterion_iff_matching : FiniteCriterion.{u} ↔ MatchingUB.{u} := by
  constructor
  · intro test c wf w
    obtain ⟨Γ,hΓ⟩ := collection_exists (preserves_zf_l
      (ct_order_l (ZFC.models_zf_l c.C) w.carrier w.order) (ZFC.models_zf_l c.C) w.generic)
    exact (criterion_iff c w wf hΓ).mp (test c wf w Γ hΓ)
  · intro m c wf w _ hΓ
    exact (criterion_iff c w wf hΓ).mpr (m c wf w)


section CompactPrefixes
variable {M : Structure.{u}} {Target : Structure.{u}} {P U : M.Domain}

/-- Proper condition and well-typed table, with no extension requirement. -/
def PrefixReady (P : M.Domain) (s : State M Target) : Prop :=
  (M.mem s.1 P ∧ s.1 ≠ P) ∧ ∀ τ A, (τ, A) ∈ s.2 → Name_d M P τ

/-- A finite prefix obeys a schedule and a finite list of allowed successors
at each step. A prefix need not have any infinite continuation. -/
inductive ScheduledPrefix (P U : M.Domain)
    (opts : Nat → State M Target → List (State M Target)) (req : Nat → Request M Target) :
    Nat → State M Target → Nat → Prop
  | zero (n : Nat) (s : State M Target) : ScheduledPrefix P U opts req n s 0
  | next {n : Nat} {s : State M Target} {k : Nat} (t : State M Target)
      (allowed : t ∈ opts n s) (ready : PrefixReady P t)
      (refines : Refines P U s t) (answer : Answers P U s t (req n))
      (tail : ScheduledPrefix P U opts req (n + 1) t k) :
      ScheduledPrefix P U opts req n s (k + 1)

private theorem ScheduledPrefix.truncate {opts : Nat → State M Target → List (State M Target)}
    {req : Nat → Request M Target} {n k l : Nat} {s : State M Target} (le : k ≤ l)
    (h : ScheduledPrefix P U opts req n s l) :
    ScheduledPrefix P U opts req n s k := by
  induction k generalizing n s l with
  | zero => exact .zero n s
  | succ k ih =>
    cases l with
    | zero => omega
    | succ l =>
      cases h with
      | next t allowed ready refines answer tail =>
        exact .next t allowed ready refines answer (ih (Nat.le_of_succ_le_succ le) tail)

/-- Finite pigeonhole for decreasing depth conditions: if the required
depths are unbounded, one member of the finite list survives all depths. -/
private theorem one_choice_all_depths {α : Type u} (xs : List α) (Q : α → Nat → Prop)
    (anti : ∀ t i j, i ≤ j → Q t j → Q t i)
    (exists_at : ∀ k, ∃ t ∈ xs, Q t k) : ∃ t ∈ xs, ∀ k, Q t k := by
  induction xs with
  | nil =>
    obtain ⟨t, ht, _⟩ := exists_at 0
    cases ht
  | cons a rest ih =>
    by_cases ha : ∀ k, Q a k
    · exact ⟨a, List.mem_cons_self, ha⟩
    · obtain ⟨i, hi⟩ := Classical.not_forall.mp ha
      have rest_at k : ∃ t ∈ rest, Q t k := by
        obtain ⟨t, ht, hQ⟩ := exists_at (max i k)
        rcases List.mem_cons.mp ht with rfl | ht
        · exact (hi (anti _ i _ (Nat.le_max_left i k) hQ)).elim
        · exact ⟨t, ht, anti t k _ (Nat.le_max_right i k) hQ⟩
      obtain ⟨t, ht, all⟩ := ih rest_at
      exact ⟨t, List.mem_cons_of_mem _ ht, all⟩

private theorem next_unbounded {opts : Nat → State M Target → List (State M Target)}
    {req : Nat → Request M Target} {n : Nat} {s : State M Target}
    (live : ∀ k, ScheduledPrefix P U opts req n s k) :
    ∃ t ∈ opts n s, PrefixReady P t ∧ Refines P U s t ∧ Answers P U s t (req n) ∧
      ∀ k, ScheduledPrefix P U opts req (n + 1) t k := by
  let Q t k := PrefixReady P t ∧ Refines P U s t ∧ Answers P U s t (req n) ∧
    ScheduledPrefix P U opts req (n + 1) t k
  have anti t i j (le : i ≤ j) (h : Q t j) : Q t i :=
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.truncate le⟩
  have exists_at k : ∃ t ∈ opts n s, Q t k := by
    cases live (k + 1) with
    | next t allowed ready refines answer tail => exact ⟨t, allowed, ready, refines, answer, tail⟩
  obtain ⟨t, ht, h⟩ := one_choice_all_depths (opts n s) Q anti exists_at
  exact ⟨t, ht, (h 0).1, (h 0).2.1, (h 0).2.2.1, fun k => (h k).2.2.2⟩

/-- Build a system from arbitrary finite solvability with finite successor
lists. The proof chooses a live path; it does not assume the input lists
already form a perpetually extendible system. -/
theorem system_of_unbounded_finite_prefixes (ord : Cond_order_d M P U P)
    {opts : Nat → State M Target → List (State M Target)} {req : Nat → Request M Target}
    {s : State M Target} (ready : PrefixReady P s)
    (fair : ∀ R n, ∃ m, n ≤ m ∧ req m = R)
    (prefixes : ∀ k, ScheduledPrefix P U opts req 0 s k) :
    ∃ good : State M Target → Prop, System P U good ∧ good s := by
  let Node n := {t : State M Target // PrefixReady P t ∧ ∀ k, ScheduledPrefix P U opts req n t k}
  let next (n : Nat) (t : Node n) : Node (n + 1) :=
    ⟨Classical.choose (next_unbounded t.2.2),
      (Classical.choose_spec (next_unbounded t.2.2)).2.1,
      (Classical.choose_spec (next_unbounded t.2.2)).2.2.2.2⟩
  let run : (n : Nat) → Node n := Nat.rec ⟨s, ready, prefixes⟩ next
  let x : Nat → State M Target := fun n => (run n).1
  have step (n : Nat) : Refines P U (x n) (x (n+1)) ∧ Answers P U (x n) (x (n+1)) (req n) :=
    ⟨(Classical.choose_spec (next_unbounded (run n).2.2)).2.2.1,
      (Classical.choose_spec (next_unbounded (run n).2.2)).2.2.2.1⟩
  have later {i j : Nat} (h : i ≤ j) : Refines P U (x i) (x j) := by
    induction h with
    | refl => exact ⟨below_refl_l ord (run i).2.1.1.1 (run i).2.1.1.2, fun _ h => h⟩
    | @step j _ ih =>
      exact ⟨below_trans_l ord (run i).2.1.1.1 (step j).1.1 ih.1,
        fun _ h => (step j).1.2 _ (ih.2 _ h)⟩
  let good t := ∃ n, x n = t
  refine ⟨good, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨0, rfl⟩⟩
  · rintro _ ⟨i, rfl⟩
    exact (run i).2.1.1
  · rintro _ ⟨i, rfl⟩
    exact (run i).2.1.2
  · rintro _ ⟨i, rfl⟩ E dense
    obtain ⟨j, le, eq⟩ := fair (.dense E) i
    have ans := (step j).2
    rw [eq] at ans
    exact ⟨x (j+1), ⟨j+1, rfl⟩, later (Nat.le_succ_of_le le),
      ans (dense_lower_l ord _ (x i).1 _ (run i).2.1.1.1 (later le).1 dense)⟩
  · rintro _ ⟨i,rfl⟩ τ A mem B bm
    obtain ⟨j, le, eq⟩ := fair (.forth τ A B) i
    have ans := (step j).2
    rw [eq] at ans
    exact ⟨x (j+1), ⟨j+1, rfl⟩, later (Nat.le_succ_of_le le),
      ans ((later le).2 _ mem) bm⟩
  · rintro _ ⟨i,rfl⟩ τ A mem σ r entry below
    obtain ⟨j, le, eq⟩ := fair (.back τ A σ r) i
    have ans := (step j).2
    rw [eq] at ans
    have hr : M.mem r P := (name_entry_l M ((run i).2.1.2 τ A mem) entry).2
    have rel := ord.trans _ _ _ (run j).2.1.1.1 (run i).2.1.1.1 hr (later le).1.2.2 below
    exact ⟨x (j+1), ⟨j+1, rfl⟩, later (Nat.le_succ_of_le le),
      ans ((later le).2 _ mem) entry rel⟩
end CompactPrefixes

/-- A finite-prefix sufficient condition for Poveda's matching Lévy generic.
Only the designated name is required to denote Γ and all demands must be
fairly scheduled. Arbitrarily long finite solution prefixes may be different
and need not be extendible individually. -/
theorem matching_of_bounded_prefixes (c : Context.{u}) (w : Window c)
    (wf : WellFounded c.M.mem)
    {Γ : (extension_l c.M (ZFC.models_zf_l c.C) w.P w.U w.P w.J).Domain}
    (coll : Collection (preserves_zf_l
      (ct_order_l (ZFC.models_zf_l c.C) w.carrier w.order)
      (ZFC.models_zf_l c.C) w.generic) (fun _ => Γ))
    {K P U p τ : c.M.Domain} (levy : Levy (ZFC.models_zf_l c.C) c.w c.δ K P U)
    (force : NamesGamma (M := c.M) P U p τ)
    {opts : Nat → State c.M (extension_l c.M (ZFC.models_zf_l c.C) w.P w.U w.P w.J) →
      List (State c.M (extension_l c.M (ZFC.models_zf_l c.C) w.P w.U w.P w.J))}
    {req : Nat → Request c.M (extension_l c.M (ZFC.models_zf_l c.C) w.P w.U w.P w.J)}
    (ready : PrefixReady P (p, [(τ, Γ)]))
    (fair : ∀ R n, ∃ m, n ≤ m ∧ req m = R)
    (prefixes : ∀ k, ScheduledPrefix P U opts req 0 (p, [(τ, Γ)]) k) :
    ∃ h : Collapse c, SameUB c w wf h := by
  obtain ⟨good, system, start⟩ := system_of_unbounded_finite_prefixes (Levy.poset _ levy)
    ready fair prefixes
  exact (criterion_iff c w wf coll).mp ⟨K, P, U, levy, p, τ, force, good, system, start⟩

#print axioms matching_of_bounded_prefixes

end UltimateL.Sealing.FiniteComparison
