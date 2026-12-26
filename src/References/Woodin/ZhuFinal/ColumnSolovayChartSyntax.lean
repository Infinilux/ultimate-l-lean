import ColumnSolovayExtra
import UltimateL_WoodinGHSCSCarrierSeparation
import UltimateL_WoodinGHRealPin

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
namespace EmptyBasis

/-- Eight graph names followed by the five literal reals z,x,f,g,p. -/
def nameSlots (i : Fin 8) : Fin 13 := ⟨i.val,by omega⟩
def litSlots (i : Fin 5) : Fin 13 := ⟨8+i.val,by omega⟩

noncomputable def rowAt (a b : Fin 13) : Rt_form_m 13 :=
  kc_rt_rename_m gh_row_real_t (fun i => [a,b,10,11].get i)

noncomputable def chartBody (ψ : Rt_form_m 3) (sign : Bool) : Rt_form_m 13 :=
  .conj (gh_real_raw_t (extra ψ sign) (extra_closed ψ sign) 10 11 nameSlots)
    (.conj (rowAt 3 9) (.conj (rowAt 4 10) (.conj (rowAt 5 11)
      (.conj (rowAt 6 12) (rowAt 7 8)))))

/-- Existential graph names are ordinary real quantifiers. -/
noncomputable def chartNames (ψ : Rt_form_m 3) (sign : Bool) : Rt_form_m 5 :=
  .existsR (.existsR (.existsR (.existsR (.existsR (.existsR (.existsR (.existsR
    (chartBody ψ sign))))))))

noncomputable def chartMatrix (ψ : Rt_form_m 3) (sign : Bool) : Rt_form_m 5 :=
  .conj (kc_rt_rename_m (ghTraceReal decode decode_closed) (fun i => [1,2,3].get i))
    (chartNames ψ sign)

variable {M : Structure.{0}}
theorem chartNames_read {E R : M.Domain} (ψ : Rt_form_m 3) (sign : Bool)
    (v : Fin 5 → M.Domain) :
    Rt_truth_d E R (chartNames ψ sign) v ↔
      ∃ a0 a1 a2 a3 a4 a5 a6 a7,
        M.mem a0 R ∧ M.mem a1 R ∧ M.mem a2 R ∧ M.mem a3 R ∧
        M.mem a4 R ∧ M.mem a5 R ∧ M.mem a6 R ∧ M.mem a7 R ∧
        Rt_truth_d E R (chartBody ψ sign)
          (Fin.cases a0 (Fin.cases a1 (Fin.cases a2 (Fin.cases a3
            (Fin.cases a4 (Fin.cases a5 (Fin.cases a6 (Fin.cases a7 v)))))))) := by
  simp only [chartNames,Rt_truth_d]
  constructor
  · rintro ⟨a7,h7,a6,h6,a5,h5,a4,h4,a3,h3,a2,h2,a1,h1,a0,h0,body⟩
    exact ⟨a0,a1,a2,a3,a4,a5,a6,a7,h0,h1,h2,h3,h4,h5,h6,h7,body⟩
  · rintro ⟨a0,a1,a2,a3,a4,a5,a6,a7,h0,h1,h2,h3,h4,h5,h6,h7,body⟩
    exact ⟨a7,h7,a6,h6,a5,h5,a4,h4,a3,h3,a2,h2,a1,h1,a0,h0,body⟩

theorem chartMatrix_read {E R z x f g p : M.Domain} (ψ : Rt_form_m 3) (sign : Bool) :
    Rt_truth_d E R (chartMatrix ψ sign) (fun i => [z,x,f,g,p].get i) ↔
      Rt_truth_d E R (ghTraceReal decode decode_closed) (fun i=>[x,f,g].get i) ∧
      Rt_truth_d E R (chartNames ψ sign) (fun i=>[z,x,f,g,p].get i) := by
  simp only [chartMatrix,Rt_truth_d,kc_rt_rename_truth_l]
  exact and_congr_left fun _ => Iff.of_eq (congrArg (Rt_truth_d E R (ghTraceReal decode decode_closed))
    (funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i=>i.elim0))))))

#print axioms chartNames_read
#print axioms chartMatrix_read
end EmptyBasis
end UltimateL.Intro.RankMarker
