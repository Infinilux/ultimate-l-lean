import UBDerivedTracePureAgreement
import AvgTreeDisagreement
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol UltimateL.RouteCol.AvgTree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K"=>ZF.modelsKP Z
local_alias "I"=>kp_pair_l K
set_option maxHeartbeats 4000000

def VpSignDisagreement (w F X U P L b τ s t x:M.Domain):Prop:=
  (VpPureSign Z w F X U P L b τ s x∧¬VpPureSign Z w F X U P L b τ t x)∨
  (¬VpPureSign Z w F X U P L b τ s x∧VpPureSign Z w F X U P L b τ t x)

include Z in
theorem vp_actual_pure_disagreement {w R F X U P L b τ Ω Q FW VT VS UT US Good z C:M.Domain}
    (real:Baire_d I w R)(oΩ:M.IsOrdinal Ω)(qp:M.IsCartesianProduct I Q w Ω)(ws:Fseq_space_d I w Q FW)
    (prod:M.IsCartesianProduct I C F F)
    (utf:M.IsSetFunctionFromTo I UT F VT)(usf:M.IsSetFunctionFromTo I US F VS)
    (goodF:M.MemberSubset Good F)(tt:∀t T,Rd_entry_d t T UT→Tree_d FW T)(ss:∀t S,Rd_entry_d t S US→Tree_d FW S)
    (pos:∀t T,Rd_entry_d t T UT→M.mem t Good→∀x,M.mem x R→
      (Tp_projection_d I w w Q FW T x↔VpPureSign Z w F X U P L b τ t x))
    (neg:∀t S,Rd_entry_d t S US→M.mem t Good→∀x,M.mem x R→
      (Tp_projection_d I w w Q FW S x↔¬VpPureSign Z w F X U P L b τ t x))
    (zr:M.mem z R):
    ∃V,M.IsSetFunctionFromTo I V C R∧
      ∀s t p x,KPair_d M p s t→Rd_entry_d p x V→M.mem s Good→M.mem t Good→
        (∃y,M.mem y R∧VpSignDisagreement Z w F X U P L b τ s t y)→VpSignDisagreement Z w F X U P L b τ s t x:=by
  obtain ⟨V,vf,read⟩:=avg_disagreement_selector Z (good:=Good) real oΩ qp ws prod utf usf tt ss zr
  refine ⟨V,vf,?_⟩
  intro s t p x pair px sg tg hit
  obtain ⟨T,_,sT⟩:=utf.2.2 s (goodF s sg)
  obtain ⟨S,_,sS⟩:=usf.2.2 s (goodF s sg)
  obtain ⟨T',_,tT⟩:=utf.2.2 t (goodF t tg)
  obtain ⟨S',_,tS⟩:=usf.2.2 t (goodF t tg)
  obtain ⟨y,yr,hy⟩:=hit
  have xR:=vf.output_mem_of_pairMember px
  have witness:∃y,M.mem y R∧
      ((Tp_projection_d I w w Q FW T y∧Tp_projection_d I w w Q FW S' y)∨
      (Tp_projection_d I w w Q FW S y∧Tp_projection_d I w w Q FW T' y)):=
    ⟨y,yr,hy.elim (fun h=>.inl ⟨(pos s T sT sg y yr).mpr h.1,(neg t S' tS tg y yr).mpr h.2⟩)
      (fun h=>.inr ⟨(neg s S sS sg y yr).mpr h.1,(pos t T' tT tg y yr).mpr h.2⟩)⟩
  exact (read s t p x T S T' S' pair px sg tg sT sS tT tS witness).elim
    (fun h=>.inl ⟨(pos s T sT sg x xR).mp h.1,(neg t S' tS tg x xR).mp h.2⟩)
    (fun h=>.inr ⟨(neg s S sS sg x xR).mp h.1,(pos t T' tT tg x xR).mp h.2⟩)

#print axioms vp_actual_pure_disagreement
end UltimateL.HODSeat.RelativeDegree.Vopenka
