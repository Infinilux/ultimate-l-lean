import ColumnGroundTruthFormula
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)

def directValTerm (n : Nat) (i : Fin n) : Term ((n+2)+n) := .bound ⟨i.val,by omega⟩
def directNewTerm (n : Nat) : Term ((n+2)+n) := .bound ⟨n,by omega⟩
def directIdxTerm (n : Nat) : Term ((n+2)+n) := .bound ⟨n+1,by omega⟩
def directMapTerm (n : Nat) (i : Fin n) : Term ((n+2)+n) := .bound ⟨n+2+i.val,by omega⟩
noncomputable def factorDirectFormula {n : Nat} (p : Formula 1 (n+1)) : Formula 1 (n+2) :=
  bindFinite n (.conj
    (finiteConj n (fun i=>rd_entry0_m (directIdxTerm n) (directValTerm n i) (directMapTerm n i)))
    (p.bind (fin_cases (directNewTerm n) (directValTerm n))))

theorem factorDirectFormula_closed {n} {p : Formula 1 (n+1)} (cl : p.FreeClosed) :
    (factorDirectFormula p).FreeClosed := by
  apply bindFinite_closed
  refine ⟨finiteConj_closed (fun i=>rd_entry0_m_freeClosed _ _ _ rfl rfl rfl),?_⟩
  apply (Definitional.Formula.freeClosed_bind_iff_of_closed _ _ p).mpr cl
  intro i
  exact Fin.cases rfl (fun _=>rfl) i

def GroundDirectAt {M : Structure.{0}} {n : Nat} (p : Formula 1 (n+1))
    (f : Fin n → M.Domain) (x y : M.Domain) : Prop :=
  ∃ u : Fin n → M.Domain,(∀ i,Rd_entry_d x (u i) (f i)) ∧
    Formula.satisfies ((⟨u,fun _=>x⟩ : Env M n).push y) p

include Z in
theorem factorDirectFormula_read {n} {p : Formula 1 (n+1)} (cl : p.FreeClosed)
    (f : Fin n → M.Domain) (x y : M.Domain) {free : FreeVarId → M.Domain} :
    Formula.satisfies (((⟨f,free⟩ : Env M n).push x).push y) (factorDirectFormula p) ↔ GroundDirectAt p f x y := by
  let ρ : Env M (n+2) := ((⟨f,free⟩ : Env M n).push x).push y
  have val (u : Fin n→M.Domain) (i : Fin n) : (directValTerm n i).eval (finiteEnv ρ u)=u i := by
    simp [directValTerm,finiteEnv,Definitional.Term.eval]
  have idx (u : Fin n→M.Domain) : (directIdxTerm n).eval (finiteEnv ρ u)=x := by
    simp only [directIdxTerm,finiteEnv,Definitional.Term.eval]
    rw [dite_eq_right (by omega)]
    have eq : (⟨n+1-n,by omega⟩ : Fin (n+2))=Fin.succ 0 := Fin.ext (by simp)
    rw [eq]; rfl
  have new (u : Fin n→M.Domain) : (directNewTerm n).eval (finiteEnv ρ u)=y := by
    simp [directNewTerm,finiteEnv,Definitional.Term.eval,ρ,Env.push]
  have fn (u : Fin n→M.Domain) (i : Fin n) : (directMapTerm n i).eval (finiteEnv ρ u)=f i := by
    simp only [directMapTerm,finiteEnv,Definitional.Term.eval]
    rw [dite_eq_right (by omega)]
    change ρ.bound ⟨n+2+i.val-n,by omega⟩ = f i
    have e : (⟨n+2+i.val-n,by omega⟩ : Fin (n+2))=i.succ.succ := Fin.ext (by simp;omega)
    rw [e]; rfl
  change Formula.satisfies ρ (factorDirectFormula p) ↔ _
  rw [factorDirectFormula,bindFinite_read]
  apply exists_congr
  intro u
  rw [Formula.satisfies_conj_iff,finiteConj_read]
  refine and_congr ?_ ?_
  · apply forall_congr'
    intro i
    exact (rd_entry0_sat_l Z.1 _ _ _ _).trans (by rw [val,idx,fn])
  · exact (Formula.satisfies_bind_closed_l ⟨p,cl⟩ (finiteEnv ρ u) (directIdxTerm n)
      (fin_cases (directNewTerm n) (directValTerm n))).trans
      (Formula.closed_env_l p cl (η:=(⟨u,fun _=>x⟩ : Env M n).push y) (funext (fun i=>by
        refine Fin.cases ?_ (fun j=>?_) i
        · exact new u
        · exact val u j)))

#print axioms factorDirectFormula_read
end UltimateL.RouteCol
