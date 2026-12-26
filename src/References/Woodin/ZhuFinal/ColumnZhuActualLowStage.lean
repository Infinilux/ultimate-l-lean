import ColumnZhuAdequateStageRead

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 4000000

variable {w η C A : M.Domain} {Φ : List Lr_formula}

/-- One true bounded forcing extension of the original collapsed hull,
over a genuine later inaccessible rank and using the exact lower
tower hit. The literal original names and filter are retained. -/
structure ZhuActualLowStage (S : ZhuFiniteAdequateCapture CM w η C A Φ)
    {i : M.Domain} (si : ZhuCapturedStage CM w η S.X i ⟨⟨w,S.omegaIn⟩⟩)
    (V : M.Domain) where
  D : M.Domain
  Q : M.Domain
  R : M.Domain
  K : M.Domain
  rankEdge : Rd_entry_d V D S.F0
  qEdge : Rd_entry_d si.conditions Q S.F0
  clean : M.Domain
  cleanIn : M.mem clean S.X
  cleanEdge : Rd_entry_d clean R S.F0
  cleanRead : ZhuCleanOrder si.conditions si.orderSet clean
  hits : ∀ q,M.mem q K↔∃ p,ZhuCapturedCondition S.X si.conditions p∧Rd_entry_d p q S.F0
  global : Gset_d Q R Q S.W0 K
  trace : M.Domain
  traceRead : Sp_inter_d V S.X trace
  traceE : M.mem trace S.E
  traceCount : M.CardinalLessOrEqual I trace w
  oldDE : M.MemberSubset D S.E
  oldDU : M.MemberSubset D S.U
  oldDcount : M.CardinalLessOrEqual I D w
  genericE : M.mem K S.E
  data : ZhuBGValues CM D Q R K
  evalE : M.MemberSubset data.base.Y S.E
  evalU : M.MemberSubset data.base.Y S.U

/-- Actual source from three ordinary stages i<j<k of the same tower.
No full ZFC of the finite-reflecting W0 is needed. -/
theorem zhu_actual_low_stage (S : ZhuFiniteAdequateCapture CM w η C A Φ)
    (hw : M.IsOmega w) {i j k : M.Domain} (kw : M.mem k w)
    (si : ZhuCapturedStage CM w η S.X i ⟨⟨w,S.omegaIn⟩⟩)
    (sj : ZhuCapturedStage CM w η S.X j ⟨⟨w,S.omegaIn⟩⟩)
    (sk : ZhuCapturedStage CM w η S.X k ⟨⟨w,S.omegaIn⟩⟩)
    (ij : M.mem si.delta sj.delta) (jk : M.mem sj.delta sk.delta)
    (wj : Woodin_d I sj.delta) (wk : Woodin_d I sk.delta) :
    Nonempty (ZhuActualLowStage CM S si sj.rankSet) := by
  let Hn : Nonempty {x // M.mem x S.H} := ⟨⟨w,S.sub.subset _ S.omegaIn⟩⟩
  let Xn : Nonempty {x // M.mem x S.X} := ⟨⟨w,S.omegaIn⟩⟩
  have trH := ZF.h_transitive_l I Z S.hereditary
  obtain ⟨ww,Vj,hww,wj',rj,sj',vrj,_⟩ := wj
  obtain ⟨www,Vk,hwww,wk',rk,_,vrk,_⟩ := wk
  have wjd : M.mem w sj.delta := hww.eq_l Z.1 hw ▸ wj'
  have wkd : M.mem w sk.delta := hwww.eq_l Z.1 hw ▸ wk'
  have sij : M.mem si.rankSet sj.rankSet := ZF.v_mem_l I Z si.rank sj.rank ij
  have sjk : M.mem sj.rankSet sk.rankSet := ZF.v_mem_l I Z sj.rank sk.rank jk
  have qj : M.mem si.conditions sj.rankSet := v_subset_mem_l I sj.rank sij
    (fun a aq=>((si.carrier a).mp aq).1.1)
  have trj := v_transitive_l I sj.rank
  obtain ⟨P,PX,pc⟩ := zhu_captured_clean_order CM hw S.reg S.above S.hereditary S.model S.sub S.elem si.condIn si.orderIn
  have pj := v_relation_mem_l I sj.rank rj.isLimitOrdinal qj pc.1
  obtain ⟨D,DW,De⟩ := S.F0iso.function.2.1 sj.rankSet sj.rankIn
  obtain ⟨P0,PW,Pe⟩ := S.F0iso.function.2.1 P PX
  obtain ⟨Q0,R0,K0,Qe,Re,kr,O,gen⟩ := zhu_ground_low_generic CM hw trH S.model S.sub S.elem
    S.omegaIn S.W0tr S.F0iso si
  have pc0 := S.clean_order_push CM hw Qe Re Pe pc
  obtain ⟨O0,gen0⟩ := zhu_clean_gset CM pc0 O gen
  have qD := (S.F0iso.member si.conditions sj.rankSet Q0 D Qe De).mp qj
  have pD := (S.F0iso.member P sj.rankSet P0 D Pe De).mp pj
  let Dn : Nonempty {x // M.mem x D} := ⟨⟨Q0,qD⟩⟩
  obtain ⟨Dt,NC⟩ := zhu_ground_inaccessible_zfc CM hw trH S.model S.sub S.elem Xn S.W0tr
    S.F0iso wjd rj sj' sj.rank De Dn
  have dW := S.W0tr D DW
  have gD : Gset_d Q0 P0 Q0 D K0 := by
    exact ⟨gen0.proper,gen0.inhabited,gen0.upward,gen0.directed,
      fun p hp a ha den=>gen0.meets p hp a (dW a ha) den⟩
  obtain ⟨raw⟩ := zhu_low_background CM Dt Dn NC qD pD O0 gD
  obtain ⟨bg⟩ := zhu_bg_values CM raw
  obtain ⟨t,tE,tt,tc⟩ := S.trace_stage CM hw kw sk rk.isLimitOrdinal
    (ZF.v_ordinal_mem_l I Z sk.rank wkd) sj.rankIn sjk
  obtain ⟨K,KE,ke⟩ := zhu_eval_low_generic CM hw S.reg S.hereditary Hn S.EH S.witness
    trj (trj si.conditions qj) tt tE (S.XE _ si.condIn)
  have kt : M.MemberSubset K t := by
    intro p hp
    have h := (ke p).mp hp
    exact (tt p).mpr ⟨h.2.1,trj si.conditions qj p h.1⟩
  have we := S.XE w S.omegaIn
  have ws : M.MemberSubset w S.E := fun x hx=>S.XE x
    (mh_natural_mem_l CM hw S.reg S.above S.hereditary S.model S.sub S.elem hx)
  obtain ⟨dE,dsub,dc,dU,du,K',kE,kU,kb,kread⟩ := zhu_eval_old_rank_contains_exact CM hw S.reg S.above S.hereditary
    Hn S.EH S.witness we ws tE KE tc kt trj tt S.F0iso S.W0tr De S.FUiso S.FUread
  have eqK : K'=K0 := Z.1.eq_of_same_members _ _ fun q=>
    (kread q).trans ((exists_congr fun p=>and_congr (ke p) Iff.rfl).trans (kr q).symm)
  have ke0 : M.mem K0 S.E := eqK ▸ kE
  obtain ⟨ye,yu⟩ := zhu_bg_eval_include CM hw S.reg S.above S.hereditary Hn S.EH S.witness
    bg dsub dc ke0 S.FUiso S.FUread
  let out : ZhuActualLowStage CM S si sj.rankSet := {
    D := D
    Q := Q0
    R := P0
    K := K0
    rankEdge := De
    qEdge := Qe
    clean := P
    cleanIn := PX
    cleanEdge := Pe
    cleanRead := pc
    hits := kr
    global := gen0
    trace := t
    traceRead := tt
    traceE := tE
    traceCount := tc
    oldDE := dsub
    oldDU := du
    oldDcount := dc
    genericE := ke0
    data := bg
    evalE := ye
    evalU := yu }
  exact ⟨out⟩

#print axioms zhu_actual_low_stage
end UltimateL.RouteCol
