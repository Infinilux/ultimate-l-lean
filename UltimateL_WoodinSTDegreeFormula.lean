import UltimateL_WoodinSTSourceData

/-! Expose the two degree-schema instances to internal Separation and
Replacement. Only the displayed bound coordinates matter. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


private theorem degree_congr {n : Nat} (φ : UnarySchema n) (ρ η : Env M n)
    (h : ∀ i, ρ.bound i = η.bound i) (S R d t : M.Domain) :
    GhLarsonDegreeValue φ ρ S R d t ↔ GhLarsonDegreeValue φ η S R d t := by
  refine exists_congr fun x => and_congr Iff.rfl (and_congr Iff.rfl
    (exists_congr fun p => exists_congr fun A => and_congr Iff.rfl (and_congr Iff.rfl ?_)))
  simp only [schema_eval]
  exact lr_env_congr_l _ (ghLarsonAtClassSchema φ).code.closed _ _
    (Fin.cases rfl (Fin.cases rfl h))

include Z in
private theorem arithmetic_read {m : Nat} (ρ : Env M m) (w S R d t : Term m) :
    Formula.satisfies ρ (ghLarsonDegreeValue_m ghLarsonArithmeticSchema (fun _ => w) S R d t) ↔
      GhLarsonDegreeValue ghLarsonArithmeticSchema
        ⟨fun _ => w.eval ρ,fun _ => w.eval ρ⟩ (S.eval ρ) (R.eval ρ) (d.eval ρ) (t.eval ρ) :=
  (ghLarsonDegreeValue_sat_l Z ghLarsonArithmeticSchema Z ρ _ _ _ _ _).trans
    (degree_congr _ _ _ (fun _ => rfl) _ _ _ _)

set_predicate_rule ghSTArithmetic := arithmetic_read

@[simp] private theorem arithmetic_closed {m : Nat} (w S R d t : Term m)
    (hw : w.freeSupport=[]) (hs : S.freeSupport=[]) (hr : R.freeSupport=[])
    (hd : d.freeSupport=[]) (ht : t.freeSupport=[]) :
    (ghLarsonDegreeValue_m ghLarsonArithmeticSchema (fun _ => w) S R d t).FreeClosed :=
  ghLarsonDegreeValue_m_freeClosed _ _ _ _ _ _ (fun _ => hw) hs hr hd ht

private def ghSTCoordTerms {m : Nat} (w S T H L F r : Term m) : Fin 7 → Term m :=
  fun i => [w,S,T,H,L,F,r].get i

include Z in
private theorem coord_read {m : Nat} (ρ : Env M m) (w S R T H L F r d t : Term m) :
    Formula.satisfies ρ (ghLarsonDegreeValue_m ghLarsonNativeCoordinateSchema
      (ghSTCoordTerms w S T H L F r) S R d t) ↔
      GhLarsonDegreeValue ghLarsonNativeCoordinateSchema
        (ghLarsonCoordinatesEnv (w.eval ρ) (S.eval ρ) (T.eval ρ) (H.eval ρ)
          (L.eval ρ) (F.eval ρ) (r.eval ρ)) (S.eval ρ) (R.eval ρ) (d.eval ρ) (t.eval ρ) := by
  rw [ghLarsonDegreeValue_sat_l Z ghLarsonNativeCoordinateSchema Z]
  refine degree_congr _ _ _ ?_ _ _ _ _
  exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
    (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i)))))))

set_predicate_rule ghSTCoord := coord_read

@[simp] private theorem coord_closed {m : Nat} (w S R T H L F r d t : Term m)
    (hw : w.freeSupport=[]) (hs : S.freeSupport=[]) (hr : R.freeSupport=[])
    (ht : T.freeSupport=[]) (hh : H.freeSupport=[]) (hl : L.freeSupport=[])
    (hf : F.freeSupport=[]) (hi : r.freeSupport=[]) (hd : d.freeSupport=[]) (hu : t.freeSupport=[]) :
    (ghLarsonDegreeValue_m ghLarsonNativeCoordinateSchema
      (ghSTCoordTerms w S T H L F r) S R d t).FreeClosed :=
  ghLarsonDegreeValue_m_freeClosed _ _ _ _ _ _
    (Fin.cases hw (Fin.cases hs (Fin.cases ht (Fin.cases hh
      (Fin.cases hl (Fin.cases hf (Fin.cases hi (fun i => Fin.elim0 i)))))))) hs hr hd hu

set_predicate GhSTGood / ghSTGood_m (w S R D Y G) in M using Z :=
  ⟪∀ d, d ∈ G ↔ d ∈ D ∧ (∃ t, ghSTArithmetic(w,S,R,d,t)) ∧ (∃ x ∈ d, x ∈ Y)⟫

set_predicate GhSTCoordGraph / ghSTCoordGraph_m (w S R T H L F r G C) in M using Z :=
  ⟪GhSTPairOnly(C) ∧ ∀ d t, rd_entry0_sat_l(d,t,C) ↔ d ∈ G ∧ ghSTCoord(w,S,R,T,H,L,F,r,d,t)⟫

#print axioms ghSTCoordGraph_sat_l
#print axioms ghSTGood_sat_l
end UltimateL.Intro.RankMarker
