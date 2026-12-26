import ColumnLargeTruth
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project
/-- Closed bounded formula kernel: equality, membership, Boolean
negation/conjunction and existential quantification over a bound variable. -/
inductive BoundedCore : Nat → Type
  | truth {n} : BoundedCore n
  | falsum {n} : BoundedCore n
  | mem {n} (i j : Fin n) : BoundedCore n
  | eq {n} (i j : Fin n) : BoundedCore n
  | neg {n} : BoundedCore n → BoundedCore n
  | conj {n} : BoundedCore n → BoundedCore n → BoundedCore n
  | ex {n} (i : Fin n) : BoundedCore (n+1) → BoundedCore n

def BoundedCore.form {n} : BoundedCore n → Formula 1 n
  | .truth => .truth
  | .falsum => .falsum
  | .mem i j => .mem (.bound i) (.bound j)
  | .eq i j => Formula.extensionalEq (.bound i) (.bound j)
  | .neg p => .neg p.form
  | .conj p q => .conj p.form q.form
  | .ex i p => Formula.existsMem (.bound i) p.form

theorem BoundedCore.closed {n} (p : BoundedCore n) : p.form.FreeClosed := by
  induction p with
  | truth | falsum => trivial
  | mem i j | eq i j => simp [BoundedCore.form,Definitional.Formula.FreeClosed,Formula.extensionalEq]
  | neg p ih => exact ih
  | conj p q ih iq => exact ⟨ih,iq⟩
  | ex i p ih => exact ⟨⟨rfl,rfl⟩,ih⟩

theorem closed_term_is_bound {n} (t : Term n) (cl : t.freeSupport=[]) : ∃ i,t=.bound i := by
  cases t with
  | bound i => exact ⟨i,rfl⟩
  | free i => contradiction

/-- Any actual project closed Delta0 formula has a bounded-core form
with the same semantics in every structure. -/
theorem bounded_core_conversion {n} {p : Formula 1 n} (d : p.IsDelta0) (cl : p.FreeClosed) :
    ∃ q : BoundedCore n,∀ {M : Structure.{0}} (ρ : Env M n),
      Formula.satisfies ρ p ↔ Formula.satisfies ρ q.form := by
  induction d with
  | truth => exact ⟨.truth,fun _=>Iff.rfl⟩
  | falsum => exact ⟨.falsum,fun _=>Iff.rfl⟩
  | mem l r =>
    obtain ⟨i,rfl⟩ := closed_term_is_bound l cl.1
    obtain ⟨j,rfl⟩ := closed_term_is_bound r cl.2
    exact ⟨.mem i j,fun _=>Iff.rfl⟩
  | atom a ha args =>
    have h : args.FreeClosed := cl
    obtain ⟨i,hi⟩ := closed_term_is_bound (args 0) (h 0)
    obtain ⟨j,hj⟩ := closed_term_is_bound (args 1) (h 1)
    cases a with
    | extensionalEq =>
      refine ⟨.eq i j,fun ρ=>?_⟩
      rw [Formula.satisfies_atom_extensionalEq_iff,BoundedCore.form,Formula.satisfies_extensionalEq_iff,hi,hj]
    | subset =>
      refine ⟨.neg (.ex i (.neg (.mem 0 j.succ))),fun ρ=>?_⟩
      rw [Formula.satisfies_atom_subset_iff,hi,hj]
      simp only [BoundedCore.form,Formula.satisfies_neg_iff,Formula.satisfies_existsMem_iff,Formula.satisfies_mem_iff,
        Definitional.Term.eval,Env.push,fin_cases_zero,fin_cases_succ]
      exact ⟨fun h ⟨a,aa,nb⟩=>nb (h a aa),fun h a aa=>Classical.byContradiction fun nb=>h ⟨a,aa,nb⟩⟩
  | neg p ih =>
    obtain ⟨q,qr⟩ := ih cl
    exact ⟨.neg q,fun ρ=>(Formula.satisfies_neg_iff _ _).trans ((not_congr (qr ρ)).trans (Formula.satisfies_neg_iff _ _).symm)⟩
  | conj p r ih ir =>
    obtain ⟨q,qr⟩ := ih cl.1
    obtain ⟨s,sr⟩ := ir cl.2
    exact ⟨.conj q s,fun ρ=>(Formula.satisfies_conj_iff _ _ _).trans ((and_congr (qr ρ) (sr ρ)).trans (Formula.satisfies_conj_iff _ _ _).symm)⟩
  | disj p r ih ir =>
    obtain ⟨q,qr⟩ := ih cl.1
    obtain ⟨s,sr⟩ := ir cl.2
    refine ⟨.neg (.conj (.neg q) (.neg s)),fun ρ=>?_⟩
    simp only [BoundedCore.form,Formula.satisfies_disj_iff,Formula.satisfies_neg_iff,Formula.satisfies_conj_iff,qr ρ,sr ρ]
    by_cases a : Formula.satisfies ρ q.form <;> by_cases b : Formula.satisfies ρ s.form <;> simp [a,b]
  | imp p r ih ir =>
    obtain ⟨q,qr⟩ := ih cl.1
    obtain ⟨s,sr⟩ := ir cl.2
    refine ⟨.neg (.conj q (.neg s)),fun ρ=>?_⟩
    simp only [BoundedCore.form,Formula.satisfies_imp_iff,Formula.satisfies_neg_iff,Formula.satisfies_conj_iff,qr ρ,sr ρ]
    by_cases a : Formula.satisfies ρ q.form <;> by_cases b : Formula.satisfies ρ s.form <;> simp [a,b]
  | iff p r ih ir =>
    obtain ⟨q,qr⟩ := ih cl.1
    obtain ⟨s,sr⟩ := ir cl.2
    refine ⟨.conj (.neg (.conj q (.neg s))) (.neg (.conj s (.neg q))),fun ρ=>?_⟩
    simp only [BoundedCore.form,Formula.satisfies_iff_iff,Formula.satisfies_neg_iff,Formula.satisfies_conj_iff,qr ρ,sr ρ]
    by_cases a : Formula.satisfies ρ q.form <;> by_cases b : Formula.satisfies ρ s.form <;> simp [a,b]
  | forallMem t d ih =>
    obtain ⟨i,rfl⟩ := closed_term_is_bound t (by simpa using cl.1.2)
    obtain ⟨q,qr⟩ := ih cl.2
    refine ⟨.neg (.ex i (.neg q)),fun ρ=>?_⟩
    simp only [BoundedCore.form,Formula.satisfies_forallMem_iff,Formula.satisfies_neg_iff,Formula.satisfies_existsMem_iff]
    exact ⟨fun h ⟨a,aa,na⟩=>na ((qr (ρ.push a)).mp (h a aa)),
      fun h a aa=> (qr (ρ.push a)).mpr (Classical.byContradiction fun na=>h ⟨a,aa,na⟩)⟩
  | existsMem t d ih =>
    obtain ⟨i,rfl⟩ := closed_term_is_bound t (by simpa using cl.1.2)
    obtain ⟨q,qr⟩ := ih cl.2
    refine ⟨.ex i q,fun ρ=>?_⟩
    simp only [BoundedCore.form,Formula.satisfies_existsMem_iff]
    exact exists_congr fun a=>and_congr_right fun _=>qr (ρ.push a)
#print axioms bounded_core_conversion
end UltimateL.RouteCol
