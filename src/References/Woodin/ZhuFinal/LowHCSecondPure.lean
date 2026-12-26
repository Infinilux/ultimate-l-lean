import UltimateL_WoodinGHHCSyntaxByNames
import UltimateL_WoodinGHRealHCRoot
import UltimateL_WoodinGHRowReal
namespace UltimateL.RouteUniform
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse

variable {M:Structure.{0}}
/-- Predicate-read recursion and exact invariance adapted from the prior UltimateL_WoodinGHVotePure proof, without unrelated vote machinery. -/
def uniformReadsPredicate : {k : Nat} → Rt_form_m k → Bool
  | _, .falsum | _, .equal .. | _, .member .. | _, .bounded .. => false
  | _, .holds .. => true
  | _, .neg p | _, .existsR p | _, .forallR p => uniformReadsPredicate p
  | _, .conj p q => uniformReadsPredicate p || uniformReadsPredicate q

theorem uniform_unread_truth {k} (p : Rt_form_m k) (h : uniformReadsPredicate p = false)
    (Y T R : M.Domain) (v : Fin k → M.Domain) :
    Rt_truth_d Y R p v ↔ Rt_truth_d T R p v := by
  induction p with
  | falsum | equal | member => exact Iff.rfl
  | holds => contradiction
  | bounded φ cl d => exact Formula.closed_env_l φ cl rfl
  | neg p ih => exact not_congr (ih h _)
  | conj p q ih jh =>
    obtain ⟨a,b⟩ := Bool.or_eq_false_iff.mp h
    exact and_congr (ih a _) (jh b _)
  | existsR p ih =>
    exact exists_congr fun x => and_congr_right fun _ => ih h (Fin.cases x v)
  | forallR p ih =>
    exact forall_congr' fun x => forall_congr' fun _ => ih h (Fin.cases x v)

theorem uniform_unread_rename {k m} (p : Rt_form_m k) (u : Fin k → Fin m) :
    uniformReadsPredicate (kc_rt_rename_m p u) = uniformReadsPredicate p := by
  induction p generalizing m with
  | falsum | equal | member | holds | bounded => rfl
  | neg p ih => exact ih u
  | conj p q ih jh => exact (congrArg (fun a => a || _) (ih u)).trans (congrArg (fun b => _ || b) (jh u))
  | existsR p ih => exact ih _
  | forallR p ih => exact ih _

/-- This includes all four real-name pins in ghFourReal and the
internal validity guards inserted by the HC compiler. -/
theorem uniform_guard_codes_unread :
    uniformReadsPredicate kc_valid_t = false ∧ uniformReadsPredicate gh_real_hc_root_t = false ∧
    uniformReadsPredicate kc_eq_t = false ∧ uniformReadsPredicate kc_mem_t = false := by
  exact ⟨rfl,rfl,rfl,rfl⟩


def khReads : {n:Nat}→Kh_form_m n→Bool
  | _,.falsum | _,.equal .. | _,.member ..=>false
  | _,.holds ..=>true
  | _,.neg p | _,.existsE p=>khReads p
  | _,.conj p q=>khReads p || khReads q

theorem kh_rename_reads {n m:Nat} (p:Kh_form_m n) (r:Fin n→Fin m) :
    khReads (kh_rename_m p r)=khReads p := by
  induction p generalizing m with
  | falsum | equal | member | holds => rfl
  | neg p ih => exact ih r
  | conj p q ih jh => exact (congrArg (fun x=>x || khReads (kh_rename_m q r)) (ih r)).trans (congrArg (fun x=>khReads p || x) (jh r))
  | existsE p ih => exact ih _

theorem kh_of_formula_pure {n:Nat} (p:Formula 1 n) (cl:p.FreeClosed) :
    khReads (Kh_form_m.of_formula_l p cl)=false := by
  induction p with
  | atom s hs v => cases s <;> rfl
  | falsum | truth | mem => rfl
  | neg p ih => exact ih cl
  | conj p q ih jh | disj p q ih jh | imp p q ih jh | iff p q ih jh =>
    simp only [Kh_form_m.of_formula_l,khReads,ih cl.1,jh cl.2,Bool.false_or]
  | existsE p ih | forallE p ih => exact ih cl

theorem kh_compile_reads {n m:Nat} (p:Kh_form_m n) (f g:Fin m) (v:Fin n→Fin m) :
    uniformReadsPredicate (kc_hc_compile_m p f g v)=khReads p := by
  induction p generalizing m with
  | falsum => rfl
  | equal i j => simp only [kc_hc_compile_m,uniform_unread_rename,uniform_guard_codes_unread.2.2.1,khReads]
  | member i j => simp only [kc_hc_compile_m,uniform_unread_rename,uniform_guard_codes_unread.2.2.2,khReads]
  | holds i => rfl
  | neg p ih => exact ih ..
  | conj p q ih jh => simp only [kc_hc_compile_m,uniformReadsPredicate,ih,jh,khReads]
  | existsE p ih => simp only [kc_hc_compile_m,uniformReadsPredicate,uniform_unread_rename,uniform_guard_codes_unread.1,ih,Bool.false_or,khReads]


#print axioms uniform_unread_truth
#print axioms kh_compile_reads
end UltimateL.RouteUniform
