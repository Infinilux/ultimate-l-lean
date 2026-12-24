import UltimateL_WoodinGHWoodinAllCheckedFormula
import UltimateL_WoodinGHWoodinPrefixDecoder

/-! A single first-stage formula for the second, collapse-forcing test:
the real parameter is decoded from the actual generic and the old
cylinder table. The old projection code, coding maps and enlarged
cardinal are free parameters of the first stage and checks in the
second. Universal forcing is used, not merely possible forcing. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive
open UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2800000

set_predicate GhNativeCollapseOrder / ghNativeCollapseOrder_m (w k D Q) in M using J, Z.1 :=
  ⟪fseq_space_sat_l(w,k,D) ∧ ∀ a b, rd_entry0_sat_l(a,b,Q) ↔ a ∈ D ∧ b ∈ D ∧ b ⊆ a⟫

theorem gh_native_collapse_cond {w k D Q : M.Domain} (h : GhNativeCollapseOrder Z w k D Q) :
    Cond_order_d M D Q D := by
  refine ⟨fun a ha => (h.2 a a).mpr ⟨ha,ha,fun _ hh => hh⟩,
    fun a b c ha _ hc ab bc => (h.2 a c).mpr ⟨ha,hc,fun d hh =>
      ((h.2 a b).mp ab).2.2 d (((h.2 b c).mp bc).2.2 d hh)⟩,?_⟩
  intro a _ edge
  exact (KP.mem_irrefl_d K D ((h.2 a D).mp edge).2.1).elim

private def checkedSlots (j : Fin 9) : Fin 11 := [1,0,1,4,5,7,8,9,2].get j

/-- Slots: generic, ω, word space, cylinder table, input code, first and
second natural-number decoding functions, collapse cardinal. -/
noncomputable def ghWoodinMarkedCollapseFormula (φ : Formula 1 6) : Formula 1 8 :=
  .existsE (.conj (ghPrefixDecode_m (.bound 3) (.bound 4) (.bound 1) (.bound 0))
    (.forallE (.forallE (.imp (ghNativeCollapseOrder_m (.bound 4) (.bound 10) (.bound 1) (.bound 0))
      ((ghWoodinAllCheckedFormula φ).rename checkedSlots)))))

theorem gh_woodin_marked_collapse_closed (φ : Formula 1 6) (fc : φ.FreeClosed) :
    (ghWoodinMarkedCollapseFormula φ).FreeClosed := by
  change _ ∧ _ ∧ _
  exact ⟨ghPrefixDecode_m_freeClosed _ _ _ _ rfl rfl rfl rfl,
    ghNativeCollapseOrder_m_freeClosed _ _ _ _ rfl rfl rfl rfl,
    (Definitional.Formula.freeClosed_rename _ _).mpr (gh_woodin_all_checked_formula_closed φ fc)⟩

def GhMarkedCollapseTest (φ : Formula 1 6) (G w S C c f g k : M.Domain) : Prop :=
  ∃ x, GhPrefixDecode S C G x ∧ ∀ D Q, GhNativeCollapseOrder Z w k D Q → ∀ q,
    M.mem q D → q ≠ D → Check_forces_at_d D Q D q φ (fun j => [w,S,c,f,g,x].get j)

theorem gh_woodin_marked_collapse_read (φ : Formula 1 6) (fc : φ.FreeClosed) (ρ : Env M 8) :
    Formula.satisfies ρ (ghWoodinMarkedCollapseFormula φ) ↔ GhMarkedCollapseTest Z φ
      (ρ.bound 0) (ρ.bound 1) (ρ.bound 2) (ρ.bound 3) (ρ.bound 4) (ρ.bound 5) (ρ.bound 6) (ρ.bound 7) := by
  simp only [ghWoodinMarkedCollapseFormula,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
    Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,Formula.satisfies_rename,gh_woodin_all_checked_formula_read Z φ fc,
    ghPrefixDecode_sat_l Z.1,ghNativeCollapseOrder_sat_l Z,GhMarkedCollapseTest]
  apply exists_congr
  intro x
  apply and_congr_right
  intro _
  apply forall_congr'
  intro D
  apply forall_congr'
  intro Q
  apply imp_congr_right
  intro _
  apply forall_congr'
  intro q
  apply imp_congr_right
  intro _
  apply imp_congr_right
  intro _
  have h : (fun i : Fin 6 => (Env.reindex ((((ρ.push x).push D).push Q)) checkedSlots).bound ⟨i.val+3,by omega⟩) =
    (fun i : Fin 6 => [ρ.bound 1,ρ.bound 2,ρ.bound 4,ρ.bound 5,ρ.bound 6,x].get i) := by
    funext i
    exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun a => a.elim0)))))) i
  rw [h]
  rfl

#print axioms gh_native_collapse_cond
#print axioms gh_woodin_marked_collapse_closed
#print axioms gh_woodin_marked_collapse_read
end UltimateL.Intro.RankMarker
