import ColumnDigitPayoff
import ColumnDirectBinaryTable
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Internal Descriptive
open UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.RouteOrdGame
local notation "d" => 8
noncomputable def vpDigitBody (φ:Formula 1 2):Formula 1 8 :=
  .conj (fn0_m (.bound 4) (.bound 4) (.bound 1))
    (.conj (fn0_m (.bound 4) (.bound 4) .newest)
      (.conj (rd_entry0_m (.bound 5) (.bound 2) (.bound 1))
        (.conj (shift_m (.bound 4) (.bound 1) (.bound 7))
          (.conj (rd_entry0_m (.bound 5) (.bound 3) .newest)
            (.conj (shift_m (.bound 4) .newest (.bound 1))
              ((vpPay_m φ).bind (fun i=>Fin.cases (.bound 6) (fun _=>.newest) i)))))))

theorem vpDigitBody_closed (φ:Formula 1 2) (cl:φ.FreeClosed):(vpDigitBody φ).FreeClosed:=by
  exact ⟨fn0_m_freeClosed _ _ _ rfl rfl rfl,fn0_m_freeClosed _ _ _ rfl rfl rfl,
    rd_entry0_m_freeClosed _ _ _ rfl rfl rfl,shift_m_freeClosed _ _ _ rfl rfl rfl,
    rd_entry0_m_freeClosed _ _ _ rfl rfl rfl,shift_m_freeClosed _ _ _ rfl rfl rfl,
    (Definitional.Formula.freeClosed_bind_iff_of_closed _ (fun i=>Fin.cases rfl (fun _=>rfl) i) _).mpr (vpPay_closed φ cl)⟩

noncomputable def vpDigitQuery (φ:Formula 1 2) (cl:φ.FreeClosed):BinarySchema 4 :=
  ⟨Definitional.ClosedFormula.of_open (.existsE (.existsE (vpDigitBody φ))) (vpDigitBody_closed φ cl)⟩

variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2000000

include Z in
theorem vp_digit_query_read (φ:Formula 1 2) (cl:φ.FreeClosed)
    (w z S x n m:M.Domain) :
    (vpDigitQuery φ cl).denote (⟨fun i=>[w,z,S,x].get i,fun _=>x⟩:Env M 4) n m↔
    ∃p c,Fn0_d w w p∧Fn0_d w w c∧Rd_entry_d z m p∧Shift w p x∧
      Rd_entry_d z n c∧Shift w c p∧
      Formula.satisfies (⟨fun i=>[S,c].get i,fun _=>S⟩:Env M 2) (vpPay_m φ) := by
  rw [BinarySchema.denote_iff]
  simp only [vpDigitQuery,Definitional.ClosedFormula.erase_of_open,Formula.satisfies_exists_iff,
    vpDigitBody,Formula.satisfies_conj_iff,fn0_sat_l Z.1,rd_entry0_sat_l Z.1,shift_sat_l Z.1,
    Formula.satisfies_bind]
  apply exists_congr
  intro p
  apply exists_congr
  intro c
  let η:Env M 8:=((((⟨fun i=>[w,z,S,x].get i,fun _=>x⟩:Env M 4).push n).push m).push p).push c
  have last : Formula.satisfies (Definitional.Env.substitute η
      (fun i=>Fin.cases (.bound 6) (fun _=>.newest) i)) (vpPay_m φ) ↔
      Formula.satisfies (⟨fun i=>[S,c].get i,fun _=>S⟩:Env M 2) (vpPay_m φ) :=
    Formula.closed_env_l _ (vpPay_closed φ cl) (funext (Fin.cases rfl (Fin.cases rfl (fun i=>i.elim0))))
  exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
    (and_congr Iff.rfl (and_congr Iff.rfl last)))))

#print axioms vp_digit_query_read
end UltimateL.RouteCol





