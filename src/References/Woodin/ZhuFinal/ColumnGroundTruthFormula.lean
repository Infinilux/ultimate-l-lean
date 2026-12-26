import ColumnFactorFormulaFinite
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)

def fnValTerm (n : Nat) (i : Fin n) : Term ((n+1)+n) := .bound ⟨i.val,by omega⟩
def fnIdxTerm (n : Nat) : Term ((n+1)+n) := .bound ⟨n,by omega⟩
def fnMapTerm (n : Nat) (i : Fin n) : Term ((n+1)+n) := .bound ⟨n+1+i.val,by omega⟩
noncomputable def factorTruthFormula {n : Nat} (p : Formula 1 n) : Formula 1 (n+1) :=
  bindFinite n (.conj
    (finiteConj n (fun i=>rd_entry0_m (fnIdxTerm n) (fnValTerm n i) (fnMapTerm n i)))
    (p.bind (fnValTerm n)))

theorem factorTruthFormula_closed {n} {p : Formula 1 n} (cl : p.FreeClosed) :
    (factorTruthFormula p).FreeClosed := by
  apply bindFinite_closed
  refine ⟨finiteConj_closed (fun i=>rd_entry0_m_freeClosed _ _ _ rfl rfl rfl),?_⟩
  exact (Definitional.Formula.freeClosed_bind_iff_of_closed (fnValTerm n) (fun _=>rfl) p).mpr cl

def GroundTruthAt {M : Structure.{0}} {n : Nat} (p : Formula 1 n)
    (f : Fin n → M.Domain) (x : M.Domain) : Prop :=
  ∃ u : Fin n → M.Domain,(∀ i,Rd_entry_d x (u i) (f i)) ∧
    Formula.satisfies (⟨u,fun _=>x⟩ : Env M n) p

include Z in
theorem factorTruthFormula_read {n} {p : Formula 1 n} (cl : p.FreeClosed)
    (f : Fin n → M.Domain) (x : M.Domain) {free : FreeVarId → M.Domain} :
    Formula.satisfies (⟨fin_cases x f,free⟩ : Env M (n+1)) (factorTruthFormula p) ↔ GroundTruthAt p f x := by
  let ρ : Env M (n+1) := ⟨fin_cases x f,free⟩
  have val (u : Fin n→M.Domain) (i : Fin n) : (fnValTerm n i).eval (finiteEnv ρ u)=u i := by
    simp [fnValTerm,finiteEnv,Definitional.Term.eval]
  have idx (u : Fin n→M.Domain) : (fnIdxTerm n).eval (finiteEnv ρ u)=x := by
    simp [fnIdxTerm,finiteEnv,Definitional.Term.eval,ρ]
  have fn (u : Fin n→M.Domain) (i : Fin n) : (fnMapTerm n i).eval (finiteEnv ρ u)=f i := by
    simp only [fnMapTerm,finiteEnv,Definitional.Term.eval]
    rw [dite_eq_right (by omega)]
    change ρ.bound ⟨n+1+i.val-n,by omega⟩ = f i
    have e : (⟨n+1+i.val-n,by omega⟩ : Fin (n+1))=i.succ := Fin.ext (by simp;omega)
    rw [e]; rfl
  change Formula.satisfies ρ (factorTruthFormula p) ↔ _
  rw [factorTruthFormula,bindFinite_read]
  apply exists_congr
  intro u
  rw [Formula.satisfies_conj_iff,finiteConj_read]
  refine and_congr ?_ ?_
  · apply forall_congr'
    intro i
    exact (rd_entry0_sat_l Z.1 _ _ _ _).trans (by rw [val,idx,fn])
  · exact (Formula.satisfies_bind_closed_l ⟨p,cl⟩ (finiteEnv ρ u) (fnIdxTerm n) (fnValTerm n)).trans
      (Formula.closed_env_l p cl (funext (val u)))

include Z in
theorem ground_truth_set {n} {p : Formula 1 n} (cl : p.FreeClosed)
    (f : Fin n → M.Domain) (R : M.Domain) :
    ∃ A,∀ x,M.mem x A ↔ M.mem x R ∧ GroundTruthAt p f x := by
  let φ : UnarySchema n := ⟨Definitional.ClosedFormula.of_open (factorTruthFormula p) (factorTruthFormula_closed cl)⟩
  let ρ : Env M n := ⟨f,fun _=>R⟩
  obtain ⟨A,ar⟩ := ZF.separation_exists_d Z φ ρ R
  refine ⟨A,fun x=>(ar x).trans (and_congr_right fun _=>?_ )⟩
  rw [UnarySchema.denote_iff]
  simp only [φ,Definitional.ClosedFormula.erase_of_open]
  exact factorTruthFormula_read Z cl f x

#print axioms ground_truth_set
end UltimateL.RouteCol
