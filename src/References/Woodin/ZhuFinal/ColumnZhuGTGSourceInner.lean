import ColumnZhuRankWindowFullEarlier
import UBEffectiveQFrameLaw
import UBEffectiveQDenseRead
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
variable {M:Structure.{0}}(Z:M.Models ZF)
set_option maxHeartbeats 7500000
set_option maxRecDepth 6500

/-- Actual source packet: [fixed 18-field deck,U,z,Λ,Pc,Qc,β0].
Only R* is interpreted by the symmetric-real forcing name.
B,V,τ, trace and X are reconstructed by the finite inner formula. -/
def zhuSourceDeckTerms:Fin 18→Term 32:=fun i=>.bound ⟨i.val,by omega⟩
def zhuSourcePacketTerms:Fin 7→Term 32:=fun i=>([.bound 24,.bound 18,.bound 19,.bound 20,.bound 21,.bound 22,.bound 23]:List (Term 32)).get i
def zhuSourceCertTerms:Fin 13→Term 32:=fun i=>([.bound 18,.bound 0,.bound 19,.bound 20,.bound 21,.bound 22,.bound 9,.bound 10,.bound 11,.bound 7,.bound 8,.bound 12,.bound 13]:List (Term 32)).get i
def zhuSourceTraceTerms:Fin 12→Term 32:=fun i=>([.bound 0,.bound 1,.bound 2,.bound 30,.bound 3,.bound 4,.bound 5,.bound 6,.bound 25,.bound 26,.bound 27,.bound 14]:List (Term 32)).get i
def zhuSourcePackTerms:Fin 11→Term 32:=fun i=>([.bound 0,.bound 1,.bound 2,.bound 30,.bound 7,.bound 8,.bound 9,.bound 10,.bound 11,.bound 12,.bound 13]:List (Term 32)).get i
def zhuSourceLeastTerms:Fin 12→Term 32:=fun i=>([.bound 25,.bound 26,.bound 3,.bound 14,.bound 27,.bound 28,.bound 30,.bound 15,.bound 16,.bound 17,.bound 23,.bound 29]:List (Term 32)).get i
def zhuSourceEarlierTerms:Fin 8→Term 32:=fun i=>([.bound 25,.bound 26,.bound 3,.bound 14,.bound 27,.bound 28,.bound 3,.bound 3]:List (Term 32)).get i

def zhuSourceFrameTerms:Fin 8→Term 32:=fun i=>([.bound 0,.bound 19,.bound 1,.bound 2,.bound 3,.bound 5,.bound 4,.bound 6]:List (Term 32)).get i
def zhuSourceDenseTerms:Fin 7→Term 32:=fun i=>([.bound 0,.bound 30,.bound 1,.bound 3,.bound 4,.bound 25,.bound 26]:List (Term 32)).get i
set_predicate ZhuGTGSourceReals / zhuGTGSourceReals_m (w R) in M using Z.1 :=
  ⟪(∀u∈R,Fn0_d(w,w,u))∧(∃r,r∈R)⟫
noncomputable def zhuGTGSourceInner:Formula 1 2:=
  rt_exists_m 30 (.conj (rt_tuple0_m zhuSourceDeckTerms (.bound 24))
    (.conj (rt_tuple0_m zhuSourcePacketTerms (.bound 31))
      (.conj (zhuGTGCertFormula.bind zhuSourceCertTerms)
        (.conj (zhuGTGTraceFormula.bind zhuSourceTraceTerms)
          (.conj (rt_tuple0_m zhuSourcePackTerms (.bound 28))
            (.conj ((zhuStableLeastFormula zhuCertTraceFormula).bind zhuSourceLeastTerms)
              (.conj ((zhuStableForceFormula zhuEarlierTraceFormula).bind zhuSourceEarlierTerms)
                (.conj (effQFrameFormula.bind zhuSourceFrameTerms)
                  (.conj (effQDenseFormula.bind zhuSourceDenseTerms)
                    (zhuGTGSourceReals_m (.bound 0) (.bound 30)))))))))))

theorem zhuGTGSourceInner_closed:zhuGTGSourceInner.FreeClosed:=
  (rt_exists_closed_l _).mpr ⟨rt_tuple0_closed_l _ _ (fun _=>rfl) rfl,
    rt_tuple0_closed_l _ _ (by decide) rfl,
    (Definitional.Formula.freeClosed_bind_iff_of_closed _ (by decide) _).mpr zhuGTGCertFormula_closed,
    (Definitional.Formula.freeClosed_bind_iff_of_closed _ (by decide) _).mpr zhuGTGTraceFormula_closed,
    rt_tuple0_closed_l _ _ (by decide) rfl,
    (Definitional.Formula.freeClosed_bind_iff_of_closed _ (by decide) _).mpr
      (zhuStableLeastFormula_closed _ zhuCertTraceFormula_closed),
    (Definitional.Formula.freeClosed_bind_iff_of_closed _ (by decide) _).mpr
      (zhuStableForceFormula_closed _ zhuEarlierTraceFormula_closed),
    (Definitional.Formula.freeClosed_bind_iff_of_closed _ (by decide) _).mpr effQFrameFormula_closed,
    (Definitional.Formula.freeClosed_bind_iff_of_closed _ (by decide) _).mpr effQDenseFormula_closed,
    zhuGTGSourceReals_m_freeClosed _ _ rfl rfl⟩

def ZhuGTGSourceInnerRead (v:Fin 30→M.Domain)(Rstar packet:M.Domain):Prop:=
    Rt_tuple_d (fun i:Fin 18=>v ⟨i.val,by omega⟩) (v 24)∧
    Rt_tuple_d (fun i:Fin 7=>[v 24,v 18,v 19,v 20,v 21,v 22,v 23].get i) packet∧
    ZhuGTGCertLaw Z (v 18) (v 0) (v 19) (v 20) (v 21) (v 22) (v 9) (v 10) (v 11) (v 7) (v 8) (v 12) (v 13)∧
    ZhuGTGTraceLaw Z (v 0) (v 1) (v 2) Rstar (v 3) (v 4) (v 5) (v 6) (v 25) (v 26) (v 27) (v 14)∧
    Rt_tuple_d (fun i:Fin 11=>[v 0,v 1,v 2,Rstar,v 7,v 8,v 9,v 10,v 11,v 12,v 13].get i) (v 28)∧
    ZhuStableLeast zhuCertTraceFormula (v 25) (v 26) (v 3) (v 14) (v 27) (v 28) Rstar (v 15) (v 16) (v 17) (v 23) (v 29)∧
    ZhuEarlierForce (v 25) (v 26) (v 3) (v 14) (v 27) (v 28)∧
    EffQFrameLaw Z (v 0) (v 19) (v 1) (v 2) (v 3) (v 5) (v 4) (v 6)∧
    EffQDenseTests Z (v 0) Rstar (v 1) (v 3) (v 4) (v 25) (v 26)∧
    ZhuGTGSourceReals (v 0) Rstar

include Z in
theorem zhuGTGSourceInner_read (ρ:Env M 2):
    Formula.satisfies ρ zhuGTGSourceInner↔∃v:Fin 30→M.Domain,ZhuGTGSourceInnerRead Z v (ρ.bound 0) (ρ.bound 1):=by
  rw [zhuGTGSourceInner,rt_exists_sat_l]
  apply exists_congr
  intro v
  let η:=rt_push_d ρ 30 v
  change Formula.satisfies η _ ↔ _
  simp only [Formula.satisfies_conj_iff,rt_tuple0_sat_l Z.1,Formula.satisfies_bind,
    zhuGTGCertFormula_read Z,zhuGTGTraceFormula_read Z,
    zhuStableLeastFormula_read Z _ zhuCertTraceFormula_closed,
    zhuStableForceFormula_read Z _ zhuEarlierTraceFormula_closed,eff_Q_frame_formula_read Z,
    effQDenseFormula,effQDenseTests_sat_l Z Z,zhuGTGSourceReals_sat_l Z]
  rfl
#print axioms zhuGTGSourceInner_read
end UltimateL.RouteCol
