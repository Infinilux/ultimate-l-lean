import ColumnTupleReflection
import UltimateL_WoodinGHRealParameter
import ColumnEmptyGeneratorRoot

/-! The exact Solovay selector for a fixed real-predicate test.
Parameters are empty generator, R, original x,f,g, and one real p.
The ordinal parameter q is minimized only inside the selected layer.
The uniqueness condition is syntactic, so it does not assume that a
weak transitive Jensen layer satisfies ZF. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
namespace EmptyBasis

/-- slots: E,q,e,R,x,f,g,p. -/
noncomputable def row (ψ : Rt_form_m 3) : Formula 1 8 :=
  .conj (KP.ord0_m (.bound 1))
    (.conj (Formula.subset .newest (.bound 3))
      (.conj (ghValue_m (.bound 1) (.bound 2) (.bound 7) .newest)
        (rt_lower_m ψ .newest (.bound 3) (fun i => .bound ⟨i.val+4,by omega⟩))))

theorem row_closed (ψ : Rt_form_m 3) : (row ψ).FreeClosed :=
  ⟨KP.ord0_m_freeClosed _ rfl, (Formula.subset_freeClosed_iff _ _).mpr ⟨rfl,rfl⟩,
    ghValue_m_freeClosed _ _ _ _ rfl rfl rfl rfl,
    rt_lower_closed_l ψ _ _ _ rfl rfl (fun _ => rfl)⟩

/-- slots: F,E,q,e,R,x,f,g,p; replace E by F. -/
def competitor : Fin 8 → Fin 9 := Fin.cases 0 (fun i => i.succ.succ)

/-- slots: q,e,R,x,f,g,p. At this q there is literally one E passing
the row formula (in an extensional source). -/
noncomputable def atQ (ψ : Rt_form_m 3) : Formula 1 7 :=
  .existsE (.conj (row ψ)
    (.forallE (.imp ((row ψ).rename competitor) (Formula.extensionalEq .newest (.bound 1)))))

theorem atQ_closed (ψ : Rt_form_m 3) : (atQ ψ).FreeClosed :=
  ⟨row_closed ψ,(Definitional.Formula.freeClosed_rename ..).mpr (row_closed ψ),Fin.cases rfl (Fin.cases rfl (fun i=>i.elim0))⟩

/-- original x remains correctly ordinal-decoded in this layer. -/
noncomputable def root : Formula 1 6 :=
  (gh_raw_od_m decode).rename (fun _ => 2)

theorem root_closed : root.FreeClosed :=
  (Definitional.Formula.freeClosed_rename ..).mpr (gh_raw_od_closed decode decode_closed)

/-- The level selector checks both original decoder and existence of a
single-valued ordinal definition of a successful predicate. -/
noncomputable def good (ψ : Rt_form_m 3) : Formula 1 6 :=
  .conj root (.existsE (atQ ψ))

theorem good_closed (ψ : Rt_form_m 3) : (good ψ).FreeClosed := ⟨root_closed,atQ_closed ψ⟩

variable {M : Structure.{0}}

def RowTruth (ψ : Rt_form_m 3) (ρ : Env M 6) (q E : M.Domain) : Prop :=
  Formula.satisfies ((ρ.push q).push E) (row ψ)

def UniqueRow (ψ : Rt_form_m 3) (ρ : Env M 6) (q E : M.Domain) : Prop :=
  RowTruth ψ ρ q E ∧ ∀ F, RowTruth ψ ρ q F → M.SameMembers F E

theorem competitor_read (ψ : Rt_form_m 3) (ρ : Env M 6) (q E F : M.Domain) :
    Formula.satisfies (((ρ.push q).push E).push F) ((row ψ).rename competitor) ↔
      RowTruth ψ ρ q F := by
  rw [Formula.satisfies_rename]
  have eq : Env.reindex (((ρ.push q).push E).push F) competitor = ((ρ.push q).push F) := by
    apply Env.mk.injEq .. |>.mpr
    exact ⟨funext (Fin.cases rfl (fun _ => rfl)),rfl⟩
  rw [eq]
  rfl

theorem atQ_read (ψ : Rt_form_m 3) (ρ : Env M 6) (q : M.Domain) :
    Formula.satisfies (ρ.push q) (atQ ψ) ↔ ∃ E, UniqueRow ψ ρ q E := by
  simp only [atQ,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,Formula.satisfies_forall_iff,
    Formula.satisfies_imp_iff,competitor_read,Formula.satisfies_extensionalEq_iff,UniqueRow,RowTruth]
  rfl

theorem good_read (ψ : Rt_form_m 3) (ρ : Env M 6) :
    Formula.satisfies ρ (good ψ) ↔ Formula.satisfies ρ root ∧ ∃ q E, UniqueRow ψ ρ q E := by
  simp only [good,Formula.satisfies_conj_iff,Formula.satisfies_exists_iff,atQ_read]

/-- View the actual ordinal q from a row, without requiring the
evaluation formula itself to be absolute. -/
theorem row_ord (ψ : Rt_form_m 3) (ρ : Env M 6) (q E : M.Domain)
    (h : RowTruth ψ ρ q E) : Formula.satisfies ((ρ.push q).push E) (KP.ord0_m (.bound 1)) :=
  (Formula.satisfies_conj_iff ..).mp h |>.1

/-- slots: E,q,e,R,x,f,g,p,z. The row at the least q, and its sign at z. -/
noncomputable def signed (ψ : Rt_form_m 3) (positive : Bool) : Formula 1 7 :=
  .existsE (.existsE (.conj ((row ψ).rename Fin.castSucc)
    (.conj (.forallE (.imp ((row ψ).rename (fun i => (competitor i).castSucc))
      (Formula.extensionalEq .newest (.bound 1))))
      (.conj (Formula.forallMem (.bound 1) (.neg ((atQ ψ).rename
        (Fin.cases 0 (fun i => i.succ.succ.succ.castSucc)))))
        (if positive then .mem (.bound 8) .newest else .neg (.mem (.bound 8) .newest))))))

theorem signed_closed (ψ : Rt_form_m 3) (positive : Bool) : (signed ψ positive).FreeClosed := by
  cases positive <;> exact ⟨(Definitional.Formula.freeClosed_rename ..).mpr (row_closed ψ),
    ⟨(Definitional.Formula.freeClosed_rename ..).mpr (row_closed ψ),Fin.cases rfl (Fin.cases rfl (fun i=>i.elim0))⟩,
    ⟨⟨rfl,rfl⟩,(Definitional.Formula.freeClosed_rename ..).mpr (atQ_closed ψ)⟩,⟨rfl,rfl⟩⟩

/-- append a literal seventh real argument at the far bound end.
This is not an ambient choice of a graph name. -/
def append (ρ : Env M 6) (z : M.Domain) : Env M 7 :=
  ⟨Fin.lastCases z ρ.bound,ρ.free⟩

theorem signed_read (ψ : Rt_form_m 3) (ρ : Env M 6) (z : M.Domain) (positive : Bool) :
    Formula.satisfies (append ρ z) (signed ψ positive) ↔
    ∃ q E, UniqueRow ψ ρ q E ∧ (∀ v, M.mem v q → ¬ ∃ F, UniqueRow ψ ρ v F) ∧
      (if positive then M.mem z E else ¬ M.mem z E) := by
  have r0 (q E : M.Domain) :
      Env.reindex (((append ρ z).push q).push E) (Fin.castSucc : Fin 8 → Fin 9) =
        ((ρ.push q).push E) := by
    apply Env.mk.injEq .. |>.mpr
    exact ⟨funext (Fin.cases rfl (Fin.cases rfl (fun i => by change Fin.lastCases z ρ.bound i.castSucc = ρ.bound i; exact Fin.lastCases_castSucc i))),rfl⟩
  have r1 (q E F : M.Domain) :
      Env.reindex ((((append ρ z).push q).push E).push F)
        (fun i => (competitor i).castSucc) = ((ρ.push q).push F) := by
    apply Env.mk.injEq .. |>.mpr
    exact ⟨funext (Fin.cases rfl (Fin.cases rfl (fun i => by change Fin.lastCases z ρ.bound i.castSucc = ρ.bound i; exact Fin.lastCases_castSucc i))),rfl⟩
  have r2 (q E v : M.Domain) :
      Env.reindex ((((append ρ z).push q).push E).push v)
        (Fin.cases 0 (fun i : Fin 6 => i.succ.succ.succ.castSucc)) = ρ.push v := by
    apply Env.mk.injEq .. |>.mpr
    exact ⟨funext (Fin.cases rfl (fun i => by change Fin.lastCases z ρ.bound i.castSucc = ρ.bound i; exact Fin.lastCases_castSucc i)),rfl⟩
  have zz (q E : M.Domain) : (.bound 8 : Term 9).eval (((append ρ z).push q).push E) = z := by
    change Fin.lastCases z ρ.bound (Fin.last 6) = z
    exact Fin.lastCases_last ..
  cases positive <;> simp only [signed,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
    Formula.satisfies_rename,r0,r1,r2,Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,
    Formula.satisfies_extensionalEq_iff,Formula.satisfies_forallMem_iff,
    Formula.satisfies_neg_iff,atQ_read,Formula.satisfies_mem_iff,RowTruth,UniqueRow,zz,ite_false,ite_true,Bool.false_eq_true,and_assoc] <;> rfl

#print axioms atQ_read
#print axioms signed_read
end EmptyBasis
end UltimateL.Intro.RankMarker
