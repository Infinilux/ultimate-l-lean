import ColumnZhuSeedBit
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 7000000
attribute [local simp] zhuSeedBit_closed

/-- The top condition of the actual whole collapse decides the original
least witness interpretation in L(S,R*). All original real parameters
and the actual ordinal seed use check names, R* the canonical Rp name. -/
set_predicate ZhuContinuationTop / zhuContinuationTop_m (w η S s x f g u) in M using Z,Z.1,(zhuSeedBit : Formula 1 7),zhuSeedBit_closed :=
  ⟪∃ P Q r o S₀ s₀ x₀ f₀ g₀ u₀,
    fp_product_sat_l(w,η,P,Q)∧rp_name_sat_l(w,η,P,r)∧(∀ a∈o,⊥)∧
    check_sat_l(o,S,S₀)∧check_sat_l(o,s,s₀)∧check_sat_l(o,x,x₀)∧check_sat_l(o,f,f₀)∧
    check_sat_l(o,g,g₀)∧check_sat_l(o,u,u₀)∧
    force_at_anchor_sat_l(rowₛ[S₀, r, s₀, x₀, f₀, g₀, u₀] , P, Q, P, o, r)⟫

/-- The retained check parameter is one actual six-field packet. -/
set_predicate ZhuQueryPacket / zhuQueryPacket_m (a η S s x f g) in M using Z.1 :=
  ⟪∃ b c d e,kpair_sat_l(a,η,b)∧kpair_sat_l(b,S,c)∧kpair_sat_l(c,s,d)∧
    kpair_sat_l(d,x,e)∧kpair_sat_l(e,f,g)⟫

set_predicate ZhuContinuationQuery / zhuContinuationQuery_m (w a u) in M using Z,Z.1 :=
  ⟪∃ η S s x f g,ZhuQueryPacket(a,η,S,s,x,f,g)∧ZhuContinuationTop(w,η,S,s,x,f,g,u)⟫

/-- The original parameter packet is checked at slot 2 and the real
whose membership is queried is slot 3. Slot 0 is an unused name. -/
noncomputable def zhuQueryFormula : Formula 1 4 :=
  zhuContinuationQuery_m (.bound 1) (.bound 2) (.bound 3)

theorem zhuQueryFormula_closed : zhuQueryFormula.FreeClosed :=
  zhuContinuationQuery_m_freeClosed _ _ _ rfl rfl rfl

theorem zhuQueryFormula_read (ρ:Env M 4) :
    Formula.satisfies ρ zhuQueryFormula ↔ ZhuContinuationQuery Z (ρ.bound 1) (ρ.bound 2) (ρ.bound 3) := by
  simp only [zhuQueryFormula,zhuContinuationQuery_sat_l Z]
  rfl

#print axioms zhuQueryFormula_read
end UltimateL.RouteCol
