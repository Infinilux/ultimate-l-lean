import UltimateL_Woodin44ODForcingRead
import UltimateL_WoodinGHLowDefinition
import YesMetaZFC.Model.Forcing.Truth.ClosedTruth

/-! Ordinary first-order forcing query for the same two-parameter
relative Jensen read on the actual values of a pair of forcing names.
No class satisfaction predicate for arbitrary formulas is used. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive
open UltimateL.Sealing UltimateL.Intro
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z

noncomputable def ghCjReadSchema (φ : Formula 1 2) (hc : φ.FreeClosed) : BinarySchema 1 :=
  ⟨Definitional.ClosedFormula.of_open
    (la_rel_m φ (.bound 2) (Fin.cases (.bound 1) (fun _ => .newest)))
    (la_rel_closed_l φ hc (.bound 2) (Fin.cases (.bound 1) (fun _ => .newest)) rfl
      (Fin.cases rfl (fun _ => rfl)))⟩

variable (ψ : BinarySchema 1)
set_predicate GhCjQuery / ghCjQuery_m (P x) in M using ψ,Z,K,Z.1 :=
  ⟪∃ b T, (∀ y, y ∈ b ↔ Formula.satisfies_extensionalEq_iff_eq(y,P) ∨
    Formula.satisfies_extensionalEq_iff_eq(y,x)) ∧ tc_sat_l(b,T) ∧
    binary_pred_anchor_l (constₛ(1,T),P,x,T)⟫

include Z
theorem gh_cj_packet_query_exact (φ : Formula 1 2) (cl : φ.FreeClosed) (P x : M.Domain) :
    GhCjQuery (M:=M) (ghCjReadSchema φ cl) P x ↔ GhCjRelativeTruth Z φ P x := by
  let ψ := ghCjReadSchema φ cl
  have exactRead (T) (s : Seed (M:=M) P x T) :
      let D := relativeModel Z T
      let p : D.Domain := ⟨P,s.contains_left Z⟩
      let r : D.Domain := ⟨x,s.contains_right Z⟩
      let env : Env D 2 := ⟨Fin.cases p (fun _ => r),fun _ => p⟩
      ψ.denote (⟨fun _ => T,fun _ => T⟩ : Env M 1) P x ↔ Formula.satisfies env φ := by
    let D := relativeModel Z T
    let p : D.Domain := ⟨P,s.contains_left Z⟩
    let r : D.Domain := ⟨x,s.contains_right Z⟩
    let η : Env D 2 := ⟨Fin.cases p (fun _ => r),fun _ => p⟩
    let ρ : Env M 1 := ⟨fun _ => T,fun _ => T⟩
    simpa only [ψ,ghCjReadSchema,schema_eval] using (la_rel_sat_l (ZF.models_kpi_l Z) T s.transitive φ cl η
      ((ρ.push P).push x) (.bound 2) (Fin.cases (.bound 1) (fun _ => .newest)) rfl
      (Fin.cases rfl (fun i => (by have h : i=0 := Fin.ext (by omega); subst i; rfl))))
  constructor
  · rintro ⟨b,T,pair,tc,h⟩
    let s : Seed (M:=M) P x T := ⟨b,pair,tc⟩
    exact ⟨T,s,(exactRead T s).mp h⟩
  · rintro ⟨T,s,h⟩
    obtain ⟨b,pa,tc⟩ := s
    exact ⟨b,T,pa,tc,(exactRead T ⟨b,pa,tc⟩).mpr h⟩

/-- In any actual generic over a full-height ground, truth forced by an
accepted condition is precisely the *ambient* L[P,u] read on the values
of the checked packet / new real names, not a read in the wrong model. -/
theorem gh_cj_actual_forces_packet {L : Structure.{0}} (W : L.Models ZF)
    (e : FullMap L M) (ord : ∀ a, M.IsOrdinal a → ∃ b, e.map b=a)
    {I S z : L.Domain} {G : L.Domain → Prop} (O : Cond_order_d L I S z)
    (gen : Generic_d L I S z G) {H : M.Domain}
    (Hactual : ∀ y, M.mem y H ↔ ∃ a, G a ∧ e.map a=y) :
    let E := extension_l L W I S z G
    ∃ j : FullMap E M, (∀ a b, Gval_d L I S z G a b → j.map b=e.map a) ∧
      ∀ (φ : Formula 1 2) (cl : φ.FreeClosed) (ρ : Env L 2) (η : Env E 2),
        (∀ k, Qval_d L I S z G (ρ.bound k) (η.bound k)) →
        ((∃ q, G q ∧ Forces_d L I S z (ghCjQuery_m (ghCjReadSchema φ cl) (.bound 0) (.bound 1)) ρ q) ↔
         GhCjRelativeTruth Z φ (j.map (η.bound 0)) (j.map (η.bound 1))) := by
  let E := extension_l L W I S z G
  let W' := preserves_zf_l O W gen
  obtain ⟨j,old,_,abs⟩ := gh_cj_generic_extension_read Z W e ord O gen Hactual
  refine ⟨j,old,?_⟩
  intro φ cl ρ η val
  let t := ghCjReadSchema φ cl
  exact (forcing_closed_truth_l W O gen (ghCjQuery_m t (.bound 0) (.bound 1))
      (ghCjQuery_m_freeClosed t _ _ rfl rfl) ρ η val).trans
    ((ghCjQuery_sat_l W' t η (.bound 0) (.bound 1)).trans
    ((gh_cj_packet_query_exact W' φ cl _ _).trans (abs φ _ _)))

#print axioms gh_cj_packet_query_exact
#print axioms gh_cj_actual_forces_packet
end UltimateL.Intro.RankMarker


