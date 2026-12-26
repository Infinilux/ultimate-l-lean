import ColumnZhuGTGCertLaw
import ColumnZhuStableInnerActualBit
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro UltimateL.Intro.RankMarker
open UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
variable {M:Structure.{0}}(Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 7000000
set_option maxRecDepth 6000

/-- Fixed effective frame and all analytic forcing/name data on the
literal R*. This is independent of the canonical certificate order. -/
set_predicate ZhuGTGTraceLaw / zhuGTGTraceLaw_m (w H h R F NP idx o Q V τ p) in M using Z,I,Z.1,K :=
  ⟪Formula.satisfies_isTransitive_iff(H) ∧ rd_closed_sat_l(H) ∧ w∈H ∧
    Formula.satisfies_isFunctionFromTo_iff(h,w,H) ∧ Formula.satisfies_isSurjectiveOnto_iff(h,w,H) ∧
    ZhuStablePosetRead(w,R,H,F,NP,idx,o,Q,V,τ) ∧ cond_order_sat_l(Q,V,Q) ∧ F∈Q ∧ p∈Q ∧
    ∀q∈Q,rd_entry0_sat_l(q,F,V)⟫

noncomputable def zhuGTGTraceFormula : Formula 1 12 :=
  zhuGTGTraceLaw_m (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)
    (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 10) (.bound 11)

theorem zhuGTGTraceFormula_closed:zhuGTGTraceFormula.FreeClosed :=
  zhuGTGTraceLaw_m_freeClosed _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

include Z in
theorem zhuGTGTraceFormula_read (ρ:Env M 12):
    Formula.satisfies ρ zhuGTGTraceFormula↔ZhuGTGTraceLaw Z (ρ.bound 0) (ρ.bound 1) (ρ.bound 2)
      (ρ.bound 3) (ρ.bound 4) (ρ.bound 5) (ρ.bound 6) (ρ.bound 7) (ρ.bound 8) (ρ.bound 9)
      (ρ.bound 10) (ρ.bound 11):=
  zhuGTGTraceLaw_sat_l Z ρ ..

include Z in
theorem zhu_gtg_trace_law (d:ZhuGTGGroundDeck M Z){NP idx o:M.Domain}
    (law:ZhuStablePosetRead Z d.w d.tr.R d.tr.H d.b NP idx o d.P d.L d.τ):
    ZhuGTGTraceLaw Z d.w d.tr.H d.tr.h d.tr.R d.b NP idx o d.P d.L d.τ d.p :=
  ⟨d.tr.tr,d.tr.rud,d.tr.wh,d.tr.hf,d.tr.ho,law,d.ord,d.bp,d.pp,d.top⟩

include Z in
/-- Read both finite actual queries into the original pinned
continuation syntax. The exact F/T labels, p, x, f, g are retained. -/
theorem zhu_gtg_ground_deck_read {U z L P Q R B V τ:M.Domain}{a:Fin 18→M.Domain}
    (cert:ZhuGTGCertLaw Z U (a 0) z L P Q (a 9) (a 10) (a 11) (a 7) (a 8) (a 12) (a 13))
    (tr:ZhuGTGTraceLaw Z (a 0) (a 1) (a 2) R (a 3) (a 4) (a 5) (a 6) B V τ (a 14)):
    ∃d:ZhuGTGGroundDeck M Z,
      d.w=a 0∧d.U=U∧d.z=z∧d.cert.lam=L∧d.cert.P=P∧d.cert.Q=Q∧
      d.cert.C=a 9∧d.cert.F=a 10∧d.cert.T=a 11∧d.cert.NP=a 7∧d.cert.one=a 8∧
      d.cert.cr=a 12∧d.cert.cd=a 13∧d.tr.H=a 1∧d.tr.h=a 2∧d.tr.R=R∧
      d.P=B∧d.L=V∧d.τ=τ∧ZhuStableInnerPins Z a d.stable:=by
  obtain ⟨d,eL,eP,eQ,eC,eF,eT,eNP,eone,ecr,ecd⟩:=zhu_gtg_cert_read Z cert
  obtain ⟨ht,hr,hwh,hf,ho,law,ord,bp,pp,top⟩:=tr
  obtain ⟨t,eH,eh,eR⟩:=zhu_checked_trace_params_exists Z d ht hr hwh hf ho (R:=R)
  let D:ZhuGTGGroundDeck M Z:=⟨a 0,U,z,d,t,B,V,a 3,a 14,τ,a 15,a 16,a 17,ord,bp,pp,top,law.2.2.2.1⟩
  refine ⟨D,rfl,rfl,rfl,eL,eP,eQ,eC,eF,eT,eNP,eone,ecr,ecd,eH,eh,eR,rfl,rfl,rfl,?_⟩
  refine ⟨rfl,rfl,rfl,rfl,rfl,?_,?_⟩
  · change ZhuStablePosetRead Z (a 0) t.R (a 1) (a 3) (a 4) (a 5) (a 6) B V τ
    rw [eR]; exact law
  · change Rt_tuple_d (zhuStableTraceSlots a t.R) t.packet
    have vals: (fun i:Fin 11=>[a 0,t.H,t.h,t.R,d.NP,d.one,d.C,d.F,d.T,d.cr,d.cd].get i)=
        zhuStableTraceSlots a t.R:=by
      rw [eH,eh,eNP,eone,eC,eF,eT,ecr,ecd];rfl
    exact vals ▸ t.pack

#print axioms zhuGTGTraceFormula_read
#print axioms zhu_gtg_trace_law
#print axioms zhu_gtg_ground_deck_read
end UltimateL.RouteCol
