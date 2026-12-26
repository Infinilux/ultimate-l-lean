import ColumnZhuEvalLowRealCover

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}}
set_option maxHeartbeats 4300000

set_predicate ZhuNatRelation / zhu_nat_relation_m (w y) in M satisfies zhu_nat_relation_read :=
  ⟪∀ p∈y,∃ n∈w,∃ m∈w,kpair0_sat_l(p,n,m)⟫

theorem zhu_nat_relation_delta {n} (w y : Term n) : (zhu_nat_relation_m w y).IsDelta0 :=
  .forallMem _ (.existsMem _ (.existsMem _ (kpair0_delta_l ..)))

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {w η C A : M.Domain} {Φ : List Lr_formula}

/-- On literal natural-relation codes the genuine evaluation collapse
is the identity, not a new real naming map. -/
theorem ZhuFiniteAdequateCapture.literal_natural_relation
    (S : ZhuFiniteAdequateCapture CM w η C A Φ) (hw : M.IsOmega w)
    {HF y : M.Domain} (hf : V_d I w HF) (hfX : M.mem HF S.X)
    (hy : M.mem y S.U) (rel : ZhuNatRelation w y) : M.mem y S.E := by
  let hn : Nonempty {x // M.mem x S.H} := ⟨⟨w,S.sub.subset _ S.omegaIn⟩⟩
  let en : Nonempty {x // M.mem x S.E} := ⟨⟨w,S.XE _ S.omegaIn⟩⟩
  have hft := v_transitive_l I hf
  have hc := ZFC.v_omega_countable_l CM hw hf
  have hfs := ch_countable_subset_l CM hw S.reg S.above S.hereditary S.model S.sub S.elem S.omegaIn hfX hc
  have we := S.XE _ S.omegaIn
  have ws : M.MemberSubset w S.E := fun n nw=>S.XE _
    (mh_natural_mem_l CM hw S.reg S.above S.hereditary S.model S.sub S.elem nw)
  obtain ⟨w',_,we'⟩ := S.FUiso.function.2.1 w we
  have eqw := mc_fixed_subset_l (ZF.models_kpi_l Z) (hw.transitive (ZF.modelsKP Z)) ws (fun _ h=>h)
    ((S.FUread w w').mp we').2
  have wefix : Rd_entry_d w w S.FU := Eq.mp (congrArg (fun z=>Rd_entry_d w z S.FU) eqw.symm) we'
  obtain ⟨y0,edge⟩ := S.FUiso.onto y hy
  let ρ : Env M 2 := ⟨fun i=>[w,y0].get i,fun _=>w⟩
  let τ : Env M 2 := ⟨fun i=>[w,y].get i,fun _=>w⟩
  let φ := zhu_nat_relation_m (.bound (0:Fin 2)) (.bound 1)
  have truth := zhu_eval_collapse_delta CM hw (ZF.h_transitive_l I Z S.hereditary)
    hn en S.EH S.witness S.Utr S.FUiso φ (by decide) (zhu_nat_relation_delta ..) (by omega) ρ τ
    (Fin.cases wefix (Fin.cases edge (fun k=>Fin.elim0 k)))
  have rr : ZhuNatRelation w y0 := (zhu_nat_relation_read Z.1 ρ (.bound (0:Fin 2)) (.bound 1)).mp
    (truth.mpr ((zhu_nat_relation_read Z.1 τ (.bound (0:Fin 2)) (.bound 1)).mpr rel))
  have sub : M.MemberSubset y0 HF := by
    intro p hp
    obtain ⟨n,nw,m,mw,pp⟩ := rr p hp
    exact ZF.v_kpair_mem_l Z (hw.isLimitOrdinal (ZF.modelsKP Z)) hf
      (ZF.v_ordinal_mem_l I Z hf nw) (ZF.v_ordinal_mem_l I Z hf mw) pp
  have eq := mc_fixed_subset_l (ZF.models_kpi_l Z) hft (fun x hx=>S.XE x (hfs x hx)) sub
    ((S.FUread y0 y).mp edge).2
  exact eq ▸ (S.FUiso.function.bound_l edge).1

/-- Actual cofinal low-stage coverage of every evaluated natural
relation. The accepting condition is recovered from the actual cofinal
G, and two successor Woodins suffice for its original low name,
background and literal embedding into U. -/
theorem zhu_actual_low_cover
    (S : ZhuFiniteAdequateCapture CM w η C A Φ) (hw : M.IsOmega w)
    {L : M.Domain} (fn : M.IsSetFunctionFromTo I η w L)
    (woodin : ∀ i δ,Rd_entry_d i δ η→Woodin_d I δ)
    (inc : ∀ i j δ ε,M.SuccessorOf j i→Rd_entry_d i δ η→Rd_entry_d j ε η→M.mem δ ε)
    {HF y : M.Domain} (hf : V_d I w HF) (hfX : M.mem HF S.X)
    (hy : M.mem y S.U) (rel : ZhuNatRelation w y) :
    ∃ i j k,∃ si : ZhuCapturedStage CM w η S.X i ⟨⟨w,S.omegaIn⟩⟩,
    ∃ sj : ZhuCapturedStage CM w η S.X j ⟨⟨w,S.omegaIn⟩⟩,
    ∃ _sk : ZhuCapturedStage CM w η S.X k ⟨⟨w,S.omegaIn⟩⟩,
    M.mem i w∧M.mem j w∧M.mem k w∧M.SuccessorOf j i∧M.SuccessorOf k j∧
    ∃ B : ZhuActualLowStage CM S si sj.rankSet,M.mem y B.data.base.Y := by
  have ye := S.literal_natural_relation CM hw hf hfX hy rel
  have yval := (S.Eread y).mp ye
  obtain ⟨a,ag,f,fX,V,VX,ff,t,ta,hit,ty⟩ := yval
  obtain ⟨aX,⟨i,iw,δ,Vi,ie,vr,ac⟩,ah⟩ := (S.Gread a).mp ag
  obtain ⟨si⟩ := S.stages i iw
  obtain ⟨j,js,jw⟩ := hw.1.2 i iw
  obtain ⟨sj⟩ := S.stages j jw
  obtain ⟨k,ks,kw⟩ := hw.1.2 j jw
  obtain ⟨sk⟩ := S.stages k kw
  have ij := inc i j si.delta sj.delta js si.edge sj.edge
  have jk := inc j k sj.delta sk.delta ks sj.edge sk.edge
  have de := fn.1.2 i δ si.delta ie si.edge
  have ve := ZF.v_unique_l I Z vr (de.symm ▸ si.rank)
  have aq := (si.carrier a).mpr (ve ▸ ac)
  obtain ⟨B⟩ := zhu_actual_low_stage CM S hw kw si sj sk ij jk (woodin j sj.delta sj.edge) (woodin k sk.delta sk.edge)
  exact ⟨i,j,k,si,sj,sk,iw,jw,kw,js,ks,B,zhu_eval_low_real_cover CM S hw si sj B ij
    (woodin i si.delta si.edge) (woodin j sj.delta sj.edge) hf hfX
    ⟨a,ag,f,fX,V,VX,ff,t,ta,hit,ty⟩ ⟨a,f,V,t,ag,aq,fX,VX,ff,ta,hit,ty⟩ rel⟩

#print axioms ZhuFiniteAdequateCapture.literal_natural_relation
#print axioms zhu_actual_low_cover
end UltimateL.RouteCol
