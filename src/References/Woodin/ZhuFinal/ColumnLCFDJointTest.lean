import ColumnLCFDParameterDeck
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (C:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate LCJointRead / lcJointRead_m (D H r δ h E1 E2 v extra) in M using C,Z,I,Z.1 :=
  ⟪∃D0 ext w R θ A P a b t u e0 e1 e2 p1 p2 F G U,
    kpair0_sat_l(D,D0,ext)∧LCProgramPacket(D0,w,R,θ,A,P,a,b,t,u,extra)∧δ∈θ∧
    e0∈R∧e1∈R∧e2∈R∧v∈R∧GhSplit(w,r,e0,p1)∧GhSplit(w,p1,e1,p2)∧GhSplit(w,p2,e2,v)∧
    LCScopedCoding(w,R,A,H,δ,P,a,b,t,u,F,G,U)∧
    LCDecodedFunction(w,R,δ,F,U,e0,h)∧
    LCDecodedSubset(w,R,δ,F,G,U,a,e1,E1)∧
    LCDecodedSubset(w,R,δ,F,G,U,a,e2,E2)⟫

/-- The one common reflected parameter block is h : δ→δ, E1, E2;
the finite test also sees the same history and the actual proxy c. -/
noncomputable def joint_test_formula (ψ:UnarySchema 8):Formula 1 4:=
  .existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.conj
    (lcJointRead_m (.bound 9) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)
    (pred_m ψ (fun i=>[.bound 5,.bound 8,.bound 1,.newest,.bound 7,.bound 9,.bound 3,.bound 2].get i) (.bound 4))))))))

theorem joint_test_closed (ψ:UnarySchema 8):(joint_test_formula ψ).FreeClosed:=by
  simp only [joint_test_formula,Definitional.Formula.FreeClosed]
  exact ⟨lcJointRead_m_freeClosed _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl,
    pred_m_freeClosed _ _ _
      (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
        (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i=>i.elim0))))))))) rfl⟩

include C in
theorem joint_test_read (ψ:UnarySchema 8) (r H c D:M.Domain):
    Formula.satisfies (⟨fun i=>[r,H,c,D].get i,fun _=>D⟩:Env M 4) (joint_test_formula ψ)↔
    ∃δ h E1 E2 v extra,LCJointRead C D H r δ h E1 E2 v extra∧
      ψ.denote (⟨fun i=>[δ,c,v,extra,H,D,E1,E2].get i,fun _=>D⟩:Env M 8) h:=by
  simp only [joint_test_formula,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
    lcJointRead_sat_l C,pred_sat_l]
  apply exists_congr
  intro δ
  apply exists_congr
  intro h
  apply exists_congr
  intro E1
  apply exists_congr
  intro E2
  apply exists_congr
  intro v
  apply exists_congr
  intro extra
  apply and_congr Iff.rfl
  rw [UnarySchema.denote_iff,UnarySchema.denote_iff]
  exact Formula.closed_env_l ψ.code.erase ψ.code.closed
    (funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i=>i.elim0)))))))))))

#print axioms joint_test_read
end UltimateL.RouteCol.LCFD
