import UBEffectiveBoundedJointGeneric
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.RouteCol UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Remark44.Bounded
open UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.HODSeat.RelativeDegree
open YesMetaZFC.Model.Forcing.Internal
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 3500000

/-- Every old projected real of U has a paired witness through T
extending this literal finite prefix. -/
set_predicate EffQPrefixGood / effQPrefixGood_m (R F N T s U) in M using J,Z.1 :=
  ⟪∀y∈R,(∃x∈R,∃t∈R,Rp_d(N,y,x,t)∧branch_sat_l(F,U,t))→
    ∃x∈R,∃t∈R,Rp_d(N,y,x,t)∧branch_sat_l(F,T,t)∧s⊆t⟫

/-- The literal old-real dense tests; no full positive-body power set
or AD is required in a model which receives these same tests. -/
set_predicate EffQDenseTests / effQDenseTests_m (w R H F N Q V) in M using J,Z.1 :=
  ⟪(∀c∈R,∀U∈Q,∃T∈Q,rd_entry0_sat_l(T,U,V)∧
      ∀y∈R,(∃x∈R,∃t∈R,Rp_d(N,y,x,t)∧branch_sat_l(F,T,t))→VpRudLe(w,H,c,y))∧
    (∀T∈Q,∀s∈F,∀U∈Q,(∀y∈R,(∃x∈R,∃t∈R,Rp_d(N,y,x,t)∧branch_sat_l(F,U,t))→
        ∃x∈R,∃t∈R,Rp_d(N,y,x,t)∧branch_sat_l(F,T,t)∧s⊆t)→
      ∃B∈Q,rd_entry0_sat_l(B,U,V)∧∃t∈F,Step_d(w,s,t)∧(∀y∈R,(∃x∈R,∃u∈R,Rp_d(N,y,x,u)∧branch_sat_l(F,B,u))→
        ∃x∈R,∃u∈R,Rp_d(N,y,x,u)∧branch_sat_l(F,T,u)∧t⊆u))∧
    (∀i∈w,∀U∈Q,∃B∈Q,rd_entry0_sat_l(B,U,V)∧∃v∈w,(∀y∈R,(∃x∈R,∃t∈R,Rp_d(N,y,x,t)∧branch_sat_l(F,B,t))→rd_entry0_sat_l(i,v,y)))⟫

noncomputable def effQDenseFormula:Formula 1 7:=
  effQDenseTests_m (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6)

theorem effQDenseFormula_closed:effQDenseFormula.FreeClosed:=by
  apply effQDenseTests_m_freeClosed <;> rfl

#print effQDenseFormula
#print axioms effQDenseFormula_closed
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
