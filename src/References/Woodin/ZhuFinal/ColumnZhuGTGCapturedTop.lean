import ColumnZhuGTGCaptureFields
import ColumnZhuGTGSourceTop
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M:Structure.{0}}(CM:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 5500000

noncomputable def zhuGTGSourceTopFormula:Formula 1 3:=
  zhuGTGSourceTop_m (.bound 0) (.bound 1) (.bound 2)
theorem zhuGTGSourceTopFormula_closed:zhuGTGSourceTopFormula.FreeClosed:=
  zhuGTGSourceTop_m_freeClosed _ _ _ rfl rfl rfl

theorem zhuGTGSourceTopFormula_read {N:Structure.{0}}(NZ:N.Models ZF)(ρ:Env N 3):
    Formula.satisfies ρ zhuGTGSourceTopFormula↔ZhuGTGSourceTop NZ (ρ.bound 0) (ρ.bound 1) (ρ.bound 2):=
  zhuGTGSourceTop_sat_l NZ ρ ..

/-- The one fixed successful top packet in the actual original
high window supplies the native actual least/earlier/density
packet in EVERY actual common-H extension of a captured old
window. The outer query is not read as a current-model formula. -/
theorem zhu_gtg_captured_top {w η C A D η0 P R L H:M.Domain}{Φ:List Lr_formula}
    (S:ZhuFiniteAdequateCapture CM w η C A Φ)(hw:M.IsOmega w)
    (dt:M.TransitiveSet D)(high:ZhuHighRankPair CM S D)
    (B:ZhuCommonHighBackground CM high.old w η0 P R L H)
    (dn:Nonempty {x // M.mem x D})(DZ:(rt_model_l D dn).Models ZF)
    (wo:M.mem w D)(ao:M.mem η D)
    {packet:(rt_model_l D dn).Domain}{p0:(ZhuBgModel CM B.B).Domain}
    (wedge:Rd_entry_d w w S.F0)(aedge:Rd_entry_d η η0 S.F0)(edge:Rd_entry_d packet.val p0.val S.F0)
    (truth:ZhuGTGSourceTop DZ ⟨w,wo⟩ ⟨η,ao⟩ packet):
    ∃e:FullMap (ZhuBgModel CM B.B) (ZhuBgExt CM B.B),
      (∀a,Gval_d (ZhuBgModel CM B.B) ⟨P,B.B.qD⟩ ⟨R,B.B.rD⟩ ⟨P,B.B.qD⟩
        (fun p=>M.mem p.val H) a (e.map a))∧
      Formula.satisfies (⟨fun i=>[B.value,e.map p0].get i,fun _=>B.value⟩:
        Env (ZhuBgExt CM B.B) 2) zhuGTGSourceInner:=by
  let N:=ZhuBgModel CM B.B
  let NZ:=ZhuBgZF CM B.B
  let G:=fun p:N.Domain=>M.mem p.val H
  let E:=ZhuBgExt CM B.B
  let ω:N.Domain:=⟨w,B.wD⟩
  let a:N.Domain:=⟨η0,B.aD⟩
  let b:N.Domain:=⟨P,B.B.qD⟩
  let q:N.Domain:=⟨R,B.B.rD⟩
  let bn:Nonempty {x // M.mem x high.old}:=⟨⟨w,high.oldw⟩⟩
  let ρ:Env (rt_model_l D dn) 3:=⟨fun i=>[⟨w,wo⟩,⟨η,ao⟩,packet].get i,fun _=>packet⟩
  let τ:Env (rt_model_l high.old bn) 3:=⟨fun i=>[ω,a,p0].get i,fun _=>p0⟩
  have pin i:Rd_entry_d (ρ.bound i).val (τ.bound i).val S.F0:=
    Fin.cases wedge (Fin.cases aedge (Fin.cases edge (fun i=>i.elim0))) i
  have q0:Formula.satisfies ρ zhuGTGSourceTopFormula:=(zhuGTGSourceTopFormula_read DZ ρ).mpr truth
  have q1:Formula.satisfies τ zhuGTGSourceTopFormula:=
    (zhu_actual_ground_rank_truth CM hw (ZF.h_transitive_l I Z S.hereditary)
      S.model S.sub S.elem ⟨⟨w,S.omegaIn⟩⟩ S.W0tr S.F0iso dt high.oldEdge dn bn
      zhuGTGSourceTopFormula zhuGTGSourceTopFormula_closed ρ τ pin).2.mp q0
  have native:ZhuGTGSourceTop NZ ω a p0:=
    (zhuGTGSourceTopFormula_read NZ (⟨τ.bound,τ.free⟩:Env N 3)).mp
      ((smem_formula_l I B.B.source bn zhuGTGSourceTopFormula τ).mp q1)
  have gen:=((B.B.source.generic_code_l I Z.1 B.B.transitive (ZF.modelsKP NZ) b q b H).mp B.B.gset).2
  obtain ⟨e,eg,_⟩:=zhu_actual_checked_map NZ B.B.order gen
  obtain ⟨o,oe⟩:=KP.exists_empty (ZF.modelsKP NZ)
  have hi:Formula.satisfies (⟨fun i=>[B.value,e.map p0].get i,fun _=>B.value⟩:Env E 2) zhuGTGSourceInner:=
    (zhu_gtg_source_top_truth NZ B.omega oe B.heights B.product B.name gen e eg B.evaluated).mp native
  exact ⟨e,eg,hi⟩

#print axioms zhu_gtg_captured_top
end UltimateL.RouteCol
