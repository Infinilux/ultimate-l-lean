import ColumnZhuCleanOrder

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 3000000

variable {w η C A : M.Domain} {Φ : List Lr_formula}

/-- Literal local generic is a subset of the cofinal hit union, hence
each value at a bounded hit is also a value of that same union. -/
theorem ZhuFiniteAdequateCapture.eval_stage (S : ZhuFiniteAdequateCapture CM w η C A Φ)
    {i : M.Domain} (iw : M.mem i w)
    (st : ZhuCapturedStage CM w η S.X i ⟨⟨w,S.omegaIn⟩⟩)
    {K y : M.Domain} (kr : ∀ a,M.mem a K↔ZhuCapturedCondition S.X st.conditions a)
    (hy : ZhuEvalValue S.X K y) : M.mem y S.E := by
  obtain ⟨a,aK,f,fX,B,BX,fn,t,ta,hit,ty⟩ := hy
  have hk := (kr a).mp aK
  exact (S.Eread y).mpr ⟨a,(S.Gread a).mpr ⟨hk.2.1,⟨i,iw,st.delta,st.rankSet,st.edge,st.rank,
    (st.carrier a).mp hk.1⟩,hk.2.2⟩,f,fX,B,BX,fn,t,ta,hit,ty⟩

theorem ZhuFiniteAdequateCapture.trace_stage (S : ZhuFiniteAdequateCapture CM w η C A Φ)
    (hw : M.IsOmega w)
    {j : M.Domain} (jw : M.mem j w)
    (st : ZhuCapturedStage CM w η S.X j ⟨⟨w,S.omegaIn⟩⟩)
    (lim : M.IsLimitOrdinal st.delta) (wv : M.mem w st.rankSet)
    {D : M.Domain} (dX : M.mem D S.X) (dV : M.mem D st.rankSet) :
    ∃ t,M.mem t S.E∧Sp_inter_d D S.X t∧M.CardinalLessOrEqual I t w := by
  obtain ⟨K,kr⟩ := zhu_stage_hit_set CM S.X st.conditions
  obtain ⟨t,ht,tr⟩ := zhu_eval_trace CM hw S.reg S.above S.hereditary S.model S.sub S.elem S.counted
    S.omegaIn st.rankIn lim st.rank wv st.carrier kr dX dV
  obtain ⟨f,fi⟩ := ZF.exists_inclusionInjection Z I (show M.MemberSubset t S.X from fun x hx=>((tr x).mp hx).1)
  obtain ⟨g,gi⟩ := S.counted
  exact ⟨t,S.eval_stage CM jw st kr ht,tr,ZF.exists_compositionInjection Z I fi gi⟩

/-- A pair-clean order is retained exactly by the already constructed
true hull collapse. -/
theorem ZhuFiniteAdequateCapture.clean_order_push
    (S : ZhuFiniteAdequateCapture CM w η C A Φ)
    (hw : M.IsOmega w) {Q R P Q0 R0 P0 : M.Domain}
    (qe : Rd_entry_d Q Q0 S.F0) (re : Rd_entry_d R R0 S.F0)
    (pe : Rd_entry_d P P0 S.F0) (clean : ZhuCleanOrder Q R P) :
    ZhuCleanOrder Q0 R0 P0 := by
  let ρ : Env M 3 := ⟨fun i=>[Q,R,P].get i,fun _=>Q⟩
  let τ : Env M 3 := ⟨fun i=>[Q0,R0,P0].get i,fun _=>Q0⟩
  let φ := zhu_clean_order_m (.bound (0:Fin 3)) (.bound 1) (.bound 2)
  have s := (zhu_clean_order_read Z.1 ρ (.bound (0:Fin 3)) (.bound 1) (.bound 2)).mpr clean
  have h := zhu_ground_collapse_delta CM hw (ZF.h_transitive_l I Z S.hereditary)
    S.model S.sub S.elem S.W0tr S.F0iso φ (by decide) (zhu_clean_order_delta ..) ρ τ
    (Fin.cases qe (Fin.cases re (Fin.cases pe (fun k=>Fin.elim0 k)))) ⟨⟨w,S.omegaIn⟩⟩
  exact (zhu_clean_order_read Z.1 τ (.bound (0:Fin 3)) (.bound 1) (.bound 2)).mp (h.mp s)

#print axioms ZhuFiniteAdequateCapture.eval_stage
#print axioms ZhuFiniteAdequateCapture.trace_stage
#print axioms ZhuFiniteAdequateCapture.clean_order_push
end UltimateL.RouteCol
