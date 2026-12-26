import ColumnZhuPairPacketImage
import UBRelativePayoffTransport
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal LargeCardinal Pmax FilterZF
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge
open UltimateL.HODSeat.UBScaleSource UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 3600000

set_predicate VpPairDecoded / vpPairDecoded_m (C t S T x y) in M using Z,I :=
  ⟪VpPairPacket(C,S,T)∧∃ w,Formula.satisfies_isOmega_iff(w)∧
    Fn0_d(w,w,t)∧Fn0_d(w,w,x)∧Fn0_d(w,w,y)∧GhSplit(w,t,x,y)⟫

noncomputable def vpPairPay_m (φ ψ:Formula 1 2):Formula 1 2 :=
  .existsE (.existsE (.existsE (.existsE (.conj
    (vpPairDecoded_m (.bound 4) (.bound 5) (.bound 3) (.bound 2) (.bound 1) .newest)
    (.conj ((vpPay_m φ).bind (fun i=>[.bound 3,.bound 1].get i))
      ((vpPay_m ψ).bind (fun i=>[.bound 2,.newest].get i)))))))

theorem vpPairPay_closed (φ ψ:Formula 1 2) (cl:φ.FreeClosed) (cr:ψ.FreeClosed):
    (vpPairPay_m φ ψ).FreeClosed := by
  exact ⟨vpPairDecoded_m_freeClosed _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl,
    (Definitional.Formula.freeClosed_bind_iff_of_closed _ (Fin.cases rfl (Fin.cases rfl (fun i=>i.elim0))) _).mpr (vpPay_closed φ cl),
    (Definitional.Formula.freeClosed_bind_iff_of_closed _ (Fin.cases rfl (Fin.cases rfl (fun i=>i.elim0))) _).mpr (vpPay_closed ψ cr)⟩

include Z in
theorem vp_pair_pay_native_read (φ ψ:Formula 1 2) (cl:φ.FreeClosed) (cr:ψ.FreeClosed) (C t:M.Domain):
    Formula.satisfies (⟨fun i=>[C,t].get i,fun _=>C⟩:Env M 2) (vpPairPay_m φ ψ)↔
    ∃ S T x y,VpPairDecoded Z C t S T x y∧
      Formula.satisfies (⟨fun i=>[S,x].get i,fun _=>S⟩:Env M 2) (vpPay_m φ)∧
      Formula.satisfies (⟨fun i=>[T,y].get i,fun _=>T⟩:Env M 2) (vpPay_m ψ) := by
  simp only [vpPairPay_m,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
    Formula.satisfies_bind]
  refine exists_congr (fun S=>exists_congr (fun T=>exists_congr (fun x=>exists_congr (fun y=>?_))))
  apply and_congr (vpPairDecoded_sat_l Z K Z.1 _ _ _ _ _ _ _)
  exact and_congr (Formula.closed_env_l _ (vpPay_closed φ cl) (funext (Fin.cases rfl (Fin.cases rfl (fun i=>i.elim0)))))
    (Formula.closed_env_l _ (vpPay_closed ψ cr) (funext (Fin.cases rfl (Fin.cases rfl (fun i=>i.elim0)))))


#print axioms vpPairPay_closed
#print axioms vp_pair_pay_native_read
end UltimateL.RouteCol
