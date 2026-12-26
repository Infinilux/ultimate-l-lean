import ColumnFixedBaireOld
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate FixedJaCert / fixedJaCert_m (s a y C) in M using K,Z.1 :=
  ⟪KP.ord0_sat_l(a) ∧ rc_matrix_anchor_sat_l[ja_op_s] (rowₛ[s] , a, y, C, s)⟫

theorem fixedJaCert_delta {n} (s a y C : Term n) :
    (fixedJaCert_m s a y C).IsDelta0 := .conj (KP.ord0_delta_l _) ((rc_value_s ja_op_s).matrix.delta0.bind_l _)

theorem fixedJaCert_iff {s a y C : M.Domain} :
    FixedJaCert (M:=M) s a y C ↔ M.IsOrdinal a ∧
      ∃ A F,Rc_cert_d ja_op_s (ja_env_l s) A F C ∧ M.mem a A ∧ Rd_entry_d a y F := by
  have row : Surface.sp_cons s Fin.elim0=(fun _ : Fin 1=>s) := funext (Fin.cases rfl (fun i=>i.elim0))
  simp only [FixedJaCert,row,ja_env_l]

include Z in
theorem fixedJaCert_value {s a y C : M.Domain} (h : FixedJaCert (M:=M) s a y C) : Ja_d s a y := by
  obtain ⟨oa,A,F,cert,aa,fy⟩ := (fixedJaCert_iff (M:=M)).mp h
  exact ⟨oa,(rc_value_sat_l Z.1 ..).mpr ⟨C,A,F,cert,aa,fy⟩⟩

include Z in
theorem fixedJaCert_exists {s a : M.Domain} (oa : M.IsOrdinal a) :
    ∃ y C,FixedJaCert (M:=M) s a y C := by
  obtain ⟨y,yy⟩ := ja_value_exists_l s (ZF.models_kpi_l Z) a
  obtain ⟨C,A,F,cert,aa,fy⟩ := (rc_value_sat_l Z.1 ja_op_s (ja_env_l s) a y).mp yy
  exact ⟨y,C,(fixedJaCert_iff (M:=M)).mpr ⟨oa,A,F,cert,aa,fy⟩⟩

#print axioms fixedJaCert_exists
end UltimateL.RouteCol
