import ColumnDirectSystemNested
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2500000

include Z in
/-- Native set-sized graph of an arbitrary fixed two-variable formula. -/
theorem vp_direct_binary_table {n:Nat} (ψ:BinarySchema n) (ρ:Env M n) (D V:M.Domain):
    ∃ L,∀d y,Rd_entry_d d y L↔M.mem d D∧M.mem y V∧ψ.denote ρ d y := by
  let e:Fin n→Term (n+3):=fun i=>.bound i.succ.succ.succ
  let φ0:Formula 1 (n+1):=.existsE (.existsE (.conj (kpair0_m (.bound 2) (.bound 1) .newest)
    (binary_pred_m ψ e (.bound 1) .newest)))
  have cl:φ0.FreeClosed:=by
    change (kpair0_m (.bound 2 : Term (n+3)) (.bound 1) .newest).FreeClosed ∧
      (binary_pred_m ψ e (.bound 1) .newest).FreeClosed
    exact ⟨kpair0_m_freeClosed _ _ _ rfl rfl rfl,
      binary_pred_closed_l ψ e (.bound 1) .newest (fun _=>rfl) rfl rfl⟩
  let φ:UnarySchema n:=⟨Definitional.ClosedFormula.of_open φ0 cl⟩
  obtain ⟨P,prod⟩:=ZF.exists_cartesianProduct Z J D V
  obtain ⟨L,lr⟩:=ZF.separation_exists_d Z φ ρ P
  have read z:φ.denote ρ z↔∃d y,KPair_d M z d y∧ψ.denote ρ d y:=by
    simp only [φ,schema_eval,Definitional.ClosedFormula.erase_of_open,φ0,Formula.satisfies_exists_iff,
      Formula.satisfies_conj_iff,kpair0_sat_l Z.1,binary_pred_sat_l]
    rfl
  refine ⟨L,fun d y=>?_⟩
  constructor
  · rintro ⟨p,pp,pL⟩
    obtain ⟨pP,pphi⟩:=(lr p).mp pL
    obtain ⟨d',dd,y',yv,pair⟩:=(prod p).mp pP
    obtain ⟨rfl,rfl⟩:=J.injective pair pp
    obtain ⟨u,v,uv,hit⟩:=(read p).mp pphi
    obtain ⟨rfl,rfl⟩:=J.injective uv pp
    exact ⟨dd,yv,hit⟩
  · rintro ⟨dd,yv,hit⟩
    obtain ⟨p,pp⟩:=J.total d y
    exact ⟨p,pp,(lr p).mpr ⟨(prod p).mpr ⟨d,dd,y,yv,pp⟩,(read p).mpr ⟨d,y,pp,hit⟩⟩⟩

#print axioms vp_direct_binary_table
end UltimateL.RouteCol

