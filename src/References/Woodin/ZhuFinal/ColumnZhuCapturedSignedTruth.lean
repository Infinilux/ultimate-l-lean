import ColumnZhuCapturedNativeMap
import ColumnZhuWindowForce

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary Descriptive
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 5600000

/-- Lift the selected bad forced sign and named real through the
actual captured source embedding into the OLD high generic model.
Only the bounded condition and natural-coordinate rows are fixed;
the high continuation packet is genuinely moved to its old collapse. -/
theorem zhu_captured_signed_truth
    {B D Q R G c L : M.Domain}
    (src : Smem_d I c B L) (bt : M.TransitiveSet B)
    (BZ : (smdl_structure_l I (R:=L) src.1.2.1).Models ZF)
    (Hdata : ZhuBGValues CM D Q R G)
    {φ : Formula 1 4} (hc : φ.FreeClosed)
    (q t w σ a τ b p : (smdl_structure_l I (R:=L) src.1.2.1).Domain)
    (g : (smdl_structure_l I (R:=L) src.1.2.1).Domain→
      (smdl_structure_l I (R:=Hdata.base.T) Hdata.base.source.1.2.1).Domain)
    (el : Pe_d g) (eqQ : q.val=Q) (eqR : t.val=R)
    (fixQ : (g q).val=q.val) (fixR : (g t).val=t.val)
    (fixw : (g w).val=w.val)
    (fixp : ∀ v,(smdl_structure_l I (R:=L) src.1.2.1).mem v q→(g v).val=v.val)
    (fixn : ∀ v,(smdl_structure_l I (R:=L) src.1.2.1).mem v w→(g v).val=v.val)
    (O : Cond_order_d (smdl_structure_l I (R:=L) src.1.2.1) q t q)
    (gen : Generic_d (smdl_structure_l I (R:=L) src.1.2.1) q t q (fun v=>M.mem v.val G))
    {x : M.Domain} (xf : Fn0_d w.val w.val x)
    (bg : M.mem b.val G) (pg : M.mem p.val G)
    (sn : Name_d (smdl_structure_l I (R:=Hdata.base.T) Hdata.base.source.1.2.1)
      ⟨Q,Hdata.base.qD⟩ (g σ))
    (force : Qs_force_d φ q t σ w a τ b p)
    (named : Fn_value_d BZ Subtype.val q t q w τ (fun v=>M.mem v.val G) x) :
    let H := smdl_structure_l I (R:=Hdata.base.T) Hdata.base.source.1.2.1
    let HZ := ZFC.models_zf_l Hdata.base.native
    let E := extension_l H HZ ⟨Q,Hdata.base.qD⟩ ⟨R,Hdata.base.rD⟩ ⟨Q,Hdata.base.qD⟩ (fun v=>M.mem v.val G)
    ∃ j:H.Domain→E.Domain,∃ y z:E.Domain,
      (∀ c,Gval_d H ⟨Q,Hdata.base.qD⟩ ⟨R,Hdata.base.rD⟩ ⟨Q,Hdata.base.qD⟩ (fun v=>M.mem v.val G) c (j c))∧
      Hdata.base.e y=x∧Formula.satisfies (⟨fun i=>[z,j (g w),j (g a),y].get i,fun _=>z⟩:Env E 4) φ := by
  dsimp only
  let N := smdl_structure_l I (R:=L) src.1.2.1
  let H := smdl_structure_l I (R:=Hdata.base.T) Hdata.base.source.1.2.1
  let HZ := ZFC.models_zf_l Hdata.base.native
  let hq : H.Domain := ⟨Q,Hdata.base.qD⟩
  let ht : H.Domain := ⟨R,Hdata.base.rD⟩
  have qe : g q=hq := Subtype.ext (fixQ.trans eqQ)
  have te : g t=ht := Subtype.ext (fixR.trans eqR)
  have Ggen := ((Hdata.base.source.generic_code_l I Z.1 Hdata.base.transitive (ZF.modelsKP HZ) hq ht hq G).mp Hdata.base.gset).2
  have gen' : Generic_d H (g q) (g t) (g q) (fun v=>M.mem v.val G) := by
    rw [qe,te];exact Ggen
  have covered (v:H.Domain) (hv:H.mem v (g w)) : ∃u,N.mem u w∧g u=v := by
    have vw : M.mem v.val w.val := fixw ▸ (smem_member_l I Hdata.base.source.1 Hdata.base.source.2 v (g w)).mp hv
    let u:N.Domain := ⟨v.val,bt _ w.property _ vw⟩
    have uw := (smem_member_l I src.1 src.2 u w).mpr vw
    exact ⟨u,uw,Subtype.ext (fixn u uw)⟩
  have accepted v (vg:M.mem v.val G) : M.mem (g v).val G := (fixp v (gen.proper v vg).1).symm ▸ vg
  have nf := named.elementary_l BZ HZ g el covered O gen gen' accepted fixn
  have ff := zhu_force_iso BZ HZ hc g el force
  have ff' : Qs_force_d φ hq ht (g σ) (g w) (g a) (g τ) (g b) (g p) := by
    rw [←qe,←te];exact ff
  have nf' : Fn_value_d HZ Subtype.val hq ht hq (g w) (g τ) (fun v=>M.mem v.val G) x := by
    rw [←qe,←te];exact nf
  obtain ⟨j,y,z,ground,eq,_,_,truth⟩ := zhu_high_named_query_truth CM Hdata hc
    (show Fn0_d (g w).val (g w).val x from fixw.symm ▸ xf) (accepted b bg) (accepted p pg) sn ff' nf'
  exact ⟨j,y,z,ground,eq,truth⟩

#print axioms zhu_captured_signed_truth
end UltimateL.RouteCol
