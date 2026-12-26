import ColumnSolovayBranchReceiver
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
namespace EmptyBasis

/-- Only literal membership, negation, conjunction and existential
quantification are needed for the finite Henkin constraints. -/
inductive GameFormula : Nat → Type
  | falsum : GameFormula n
  | mem : Fin n → Fin n → GameFormula n
  | neg : GameFormula n → GameFormula n
  | conj : GameFormula n → GameFormula n → GameFormula n
  | ex : GameFormula (n+1) → GameFormula n

namespace GameFormula
variable {M : Structure.{0}}

def truth : GameFormula n := .neg .falsum
def imp (a b : GameFormula n) : GameFormula n := .neg (.conj a (.neg b))
def iff' (a b : GameFormula n) : GameFormula n := .conj (imp a b) (imp b a)
def all (a : GameFormula (n+1)) : GameFormula n := .neg (.ex (.neg a))

def eval : {n : Nat} → GameFormula n → (Fin n→M.Domain) → Prop
  | _,.falsum,_ => False
  | _,.mem a b,v => M.mem (v a) (v b)
  | _,.neg a,v => ¬eval a v
  | _,.conj a b,v => eval a v ∧ eval b v
  | _,.ex a,v => ∃ x, eval a (Fin.cases x v)

theorem eval_imp (a b : GameFormula n) (v : Fin n→M.Domain) :
    eval (imp a b) v ↔ (eval a v → eval b v) :=
  ⟨fun h p=>Classical.byContradiction fun nb=>h ⟨p,nb⟩,fun h ⟨p,nb⟩=>nb (h p)⟩

theorem eval_iff' (a b : GameFormula n) (v : Fin n→M.Domain) :
    eval (iff' a b) v ↔ (eval a v ↔ eval b v) :=
  (and_congr (eval_imp a b v) (eval_imp b a v)).trans iff_iff_implies_and_implies.symm

theorem eval_all (a : GameFormula (n+1)) (v : Fin n→M.Domain) :
    eval (all a) v ↔ ∀ x,eval a (Fin.cases x v) :=
  ⟨fun h x=>Classical.byContradiction fun no=>h ⟨x,no⟩,fun h ⟨x,no⟩=>no (h x)⟩

private def idx {n} (t : Term n) (h : t.freeSupport=[]) : Fin n :=
  match t with
  | .bound i => i
  | .free _ => nomatch h
private theorem idx_exact {n} (t : Term n) (h : t.freeSupport=[]) (ρ : Env M n) :
    ρ.bound (idx t h)=t.eval ρ := by
  cases t with
  | bound _=>rfl
  | free _=>cases h

/-- Actual syntactic elimination of extensional-equality and subset atoms. -/
def compile : {n : Nat} → (φ : Formula 1 n) → φ.FreeClosed → GameFormula n
  | _,.falsum,_ => .falsum
  | _,.truth,_ => truth
  | _,.mem a b,h => .mem (idx a h.1) (idx b h.2)
  | _,.atom .extensionalEq _ v,h => all (iff' (.mem 0 (idx (v 0) (h 0)).succ) (.mem 0 (idx (v 1) (h 1)).succ))
  | _,.atom .subset _ v,h => all (imp (.mem 0 (idx (v 0) (h 0)).succ) (.mem 0 (idx (v 1) (h 1)).succ))
  | _,.neg a,h => .neg (compile a h)
  | _,.conj a b,h => .conj (compile a h.1) (compile b h.2)
  | _,.disj a b,h => .neg (.conj (.neg (compile a h.1)) (.neg (compile b h.2)))
  | _,.imp a b,h => imp (compile a h.1) (compile b h.2)
  | _,.iff a b,h => iff' (compile a h.1) (compile b h.2)
  | _,.existsE a,h => .ex (compile a h)
  | _,.forallE a,h => all (compile a h)

theorem compile_exact {n} (φ : Formula 1 n) (cl : φ.FreeClosed) (ρ : Env M n) :
    eval (compile φ cl) ρ.bound ↔ Formula.satisfies ρ φ := by
  induction φ <;> simp only [Definitional.Formula.FreeClosed] at cl
  case falsum => exact (Formula.satisfies_falsum_iff ρ).symm
  case truth => exact ⟨fun _=>(Formula.satisfies_truth_iff _).mpr trivial,fun _ h=>h⟩
  case mem a b => rw [compile,eval,idx_exact,idx_exact,Formula.satisfies_mem_iff]
  case atom r hr v =>
    cases r
    · simp only [compile,eval_all,eval_iff',eval,Fin.cases_zero,Fin.cases_succ,idx_exact,
        Formula.satisfies_atom_extensionalEq_iff]
    · simp only [compile,eval_all,eval_imp,eval,Fin.cases_zero,Fin.cases_succ,idx_exact,
        Formula.satisfies_atom_subset_iff]
  case neg a ih => exact (not_congr (ih cl ρ)).trans (Formula.satisfies_neg_iff ..).symm
  case conj a b ih jh =>
    exact (and_congr (ih cl.1 ρ) (jh cl.2 ρ)).trans (Formula.satisfies_conj_iff ..).symm
  case disj a b ih jh =>
    simp only [compile,eval,ih cl.1 ρ,jh cl.2 ρ,Formula.satisfies_disj_iff]
    exact ⟨fun h=>(Classical.em (Formula.satisfies ρ a)).elim Or.inl
      (fun no=>.inr (Classical.byContradiction fun nb=>h ⟨no,nb⟩)),fun h ⟨na,nb⟩=>h.elim na nb⟩
  case imp a b ih jh =>
    exact (eval_imp ..).trans ((imp_congr (ih cl.1 ρ) (jh cl.2 ρ)).trans (Formula.satisfies_imp_iff ..).symm)
  case iff a b ih jh =>
    exact (eval_iff' ..).trans ((iff_congr (ih cl.1 ρ) (jh cl.2 ρ)).trans (Formula.satisfies_iff_iff ..).symm)
  case existsE a ih =>
    simp only [compile,eval,Formula.satisfies_exists_iff]
    refine exists_congr fun x=> ?_
    have eq : Fin.cases x ρ.bound = (ρ.push x).bound := funext (Fin.cases rfl (fun _=>rfl))
    exact eq.symm ▸ ih cl (ρ.push x)
  case forallE a ih =>
    rw [compile,eval_all,Formula.satisfies_forall_iff]
    refine forall_congr' fun x=> ?_
    have eq : Fin.cases x ρ.bound = (ρ.push x).bound := funext (Fin.cases rfl (fun _=>rfl))
    exact eq.symm ▸ ih cl (ρ.push x)

#print axioms compile_exact
end GameFormula
end EmptyBasis
end UltimateL.Intro.RankMarker
