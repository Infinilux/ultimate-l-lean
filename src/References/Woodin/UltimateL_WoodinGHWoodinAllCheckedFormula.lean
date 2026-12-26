import UltimateL_WoodinGHWoodinProjectionFormula

/-! The first-order version of the *universal*, not merely possible,
checked forcing statement. Łoś can be applied to this single literal
formula in the varying HOD ultrapower. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project
variable {M : Structure.{0}} (Z : M.Models ZF)

noncomputable def ghWoodinAllCheckedFormula (φ : Formula 1 6) : Formula 1 9 :=
  Formula.forallMem (.bound 0) (.imp
    (.neg (Formula.extensionalEq (.bound 0) (.bound 3)))
    (Formula.existsMem (.bound 1) (Formula.existsMem (.bound 2)
      (.conj (entry_m (.bound 2) (.bound 1) (.bound 4))
        (.conj (entry_m (.bound 2) (.bound 0) (.bound 4))
          (ck_force_at_m φ
            (fun i => .bound ⟨i.val+6,by omega⟩)
            (.bound 3) (.bound 4) (.bound 5) (.bound 1) (.bound 0)))))))

theorem gh_woodin_all_checked_formula_closed (φ : Formula 1 6) (fc : φ.FreeClosed) : (ghWoodinAllCheckedFormula φ).FreeClosed := by
  unfold ghWoodinAllCheckedFormula
  apply (Formula.forallMem_freeClosed _ _).mpr
  refine ⟨rfl, ?_, ?_⟩
  · exact (Formula.extensionalEq_freeClosed_iff ..).mpr ⟨rfl,rfl⟩
  · apply (Formula.existsMem_freeClosed _ _).mpr
    refine ⟨rfl,?_⟩
    apply (Formula.existsMem_freeClosed _ _).mpr
    refine ⟨rfl, ?_, ?_, ?_⟩
    · exact entry_m_freeClosed _ _ _ rfl rfl rfl
    · exact entry_m_freeClosed _ _ _ rfl rfl rfl
    · exact ck_force_at_closed_l _ _ _ _ _ _ _ fc
        (fun _ => rfl) rfl rfl rfl rfl rfl

include Z in
theorem gh_woodin_all_checked_formula_read (φ : Formula 1 6) (fc : φ.FreeClosed) (ρ : Env M 9) :
    Formula.satisfies ρ (ghWoodinAllCheckedFormula φ) ↔
      ∀ q, M.mem q (ρ.bound 0) → q ≠ ρ.bound 2 →
        Check_forces_at_d (ρ.bound 0) (ρ.bound 1) (ρ.bound 2) q
          φ (fun i => ρ.bound ⟨i.val+3,by omega⟩) := by
  simp only [ghWoodinAllCheckedFormula,Formula.satisfies_forallMem_iff,
    Formula.satisfies_imp_iff,Formula.satisfies_neg_iff,Formula.satisfies_extensionalEq_iff_eq Z.1,
    Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,entry_sat_l M Z.1,
    ck_force_at_sat_l Z.1 _ φ fc]
  constructor
  · intro h q hq nq
    obtain ⟨b,hb,p,hp,qb,qp,t,checks,forced⟩ := h q hq nq
    exact ⟨hq,nq,b,p,hb,hp,qb,qp,t,checks,forced⟩
  · intro h q hq nq
    obtain ⟨_,_,b,p,hb,hp,qb,qp,t,checks,forced⟩ := h q hq nq
    exact ⟨b,hb,p,hp,qb,qp,t,checks,forced⟩

#print axioms gh_woodin_all_checked_formula_closed
#print axioms gh_woodin_all_checked_formula_read
end UltimateL.Intro.RankMarker
