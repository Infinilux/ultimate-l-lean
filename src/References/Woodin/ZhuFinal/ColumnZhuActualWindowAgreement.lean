import ColumnZhuWindowBairePin
import ColumnZhuGTGCapturedComparison

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M:Structure.{0}} (CM:M.Models ZFC)
local_alias "Z"=>ZFC.models_zf_l CM
local_alias "I"=>kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 12000000
set_option maxRecDepth 7000

/-- The original high rank's actual fixed stable packet gives the
universal OLD-real agreement law. For each old real one fresh
zero-prefix capture suffices; the actual GTG comparison and the exact
fixed continuation read give the needed comparison. This theorem does
not use a stationary bad condition or a previously assumed good hull. -/
theorem zhu_actual_window_agreement
    {w η m D P R L HF Rold P_low:M.Domain}
    (hw:M.IsOmega w) (fn:M.IsSetFunctionFromTo I η w L)
    (woodin:∀i δ,Rd_entry_d i δ η→Woodin_d I δ)
    (inc:∀i j δ ε,M.SuccessorOf j i→Rd_entry_d i δ η→Rd_entry_d j ε η→M.mem δ ε)
    (rank:V_d I m D) (above:M.mem w m)
    (reg:M.IsRegularCardinal I m) (strong:M.IsStrongLimitCardinal I m)
    (allbelow:∀i δ,Rd_entry_d i δ η→M.mem δ m)
    (av:M.mem η D) (pv:M.mem P D) (rv:M.mem R D) (lv:M.mem L D)
    (hf:V_d I w HF) (prod:Fp_product_d Z w η P R)
    (dn:Nonempty {x // M.mem x D})
    (DZ:(rt_model_l D dn).Models ZF)
    (orig:ZhuGTGOriginalWindow (w:=w) (η:=η) dn DZ)
    (real:Baire_d I w Rold) (rd:M.mem Rold D)
    (lowtr:M.TransitiveSet P_low) (lowct:M.CardinalLessOrEqual I P_low w)
    (low:∀i:Fin 18,i.val<9∨14≤i.val→M.mem (orig.a i).val P_low)
    (cnt:∃f:Nat→M.Domain,Function.Surjective f):
    Formula.satisfies (⟨fun i=>[⟨w,orig.wo⟩,orig.s 8,orig.s 0,⟨Rold,rd⟩].get i,
      fun _=>orig.s 0⟩:Env (rt_model_l D dn) 4) zhuWindowAgreementFormula:=by
  let W:=rt_model_l D dn
  let ρ:Env W 4:=⟨fun i=>[⟨w,orig.wo⟩,orig.s 8,orig.s 0,⟨Rold,rd⟩].get i,fun _=>orig.s 0⟩
  let markers:List M.Domain:=P_low::(List.ofFn (fun i:Fin 18=>(orig.a i).val)++List.ofFn (fun i:Fin 9=>(orig.s i).val))
  apply zhu_window_agreement_from_zero_cases CM hw fn woodin inc rank above reg strong allbelow av pv rv lv hf prod dn DZ ρ rfl markers
  intro u ur C b all
  let S:=b.capture
  let high:=b.high
  let B:=b.B
  have mark (v:M.Domain) (hv:v∈markers):M.mem v S.X:=
    S.marker v (all v (List.mem_append.mpr (.inr hv)))
  have ax i:M.mem (orig.a i).val S.X:=mark _ (List.mem_cons.mpr (.inr (List.mem_append.mpr (.inl (List.mem_ofFn.mpr ⟨i,rfl⟩)))))
  have sx i:M.mem (orig.s i).val S.X:=mark _ (List.mem_cons.mpr (.inr (List.mem_append.mpr (.inr (List.mem_ofFn.mpr ⟨i,rfl⟩)))))
  have lowX:M.mem P_low S.X:=mark _ (List.mem_cons.mpr (.inl rfl))
  have uX:M.mem u.val S.X:=S.marker _ (all _ (by simp))
  have RX:M.mem Rold S.X:=S.marker _ (all _ (by
    apply List.mem_append.mpr; left
    exact List.mem_iff_get.mpr ⟨⟨10,by simp⟩,rfl⟩))
  have ⟨e0w,e1w⟩:=zhu_gtg_counted_pin CM S hw lowtr lowct lowX (low 0 (.inl (by decide)))
  have w0:Rd_entry_d w w S.F0:=by simpa only [orig.wEq] using e0w
  have w1:Rd_entry_d w w S.FU:=by simpa only [orig.wEq] using e1w
  obtain ⟨cmp⟩:=zhu_gtg_captured_comparison CM S hw (v_transitive_l I rank) high B orig ax sx
    lowtr lowct lowX low b.ae b.rs b.baire cnt
  have dt:=v_transitive_l I rank
  let j:FullMap W M:=⟨Subtype.val,fun _ _ h=>Subtype.ext h,
    fun a z=>⟨fun hz=>⟨⟨z,dt a.val a.property z hz⟩,hz,rfl⟩,by rintro ⟨a,h,rfl⟩;exact h⟩⟩
  have ur' : Fn0_d w w u.val :=
    (zhu_full_fn0_iff DZ Z j.map j.inj j.full (D:=ρ.bound 0) (R:=ρ.bound 0) (x:=u)).mp ur
  have uf:=fn0_function_l (ZF.modelsKP Z) ur'
  have rel:ZhuNatRelation w u.val:=by
    intro p hp
    obtain ⟨n,v,pair⟩:=uf.1.1 p hp
    have ent:Rd_entry_d n v u.val:=⟨p,pair,hp⟩
    exact ⟨n,uf.input_mem_of_pairMember ent,v,uf.output_mem_of_pairMember ent,pair⟩
  obtain ⟨_,u0D,ur0⟩:=high.old_real_pin CM S hw rank above hf
    (S.marker HF (all _ (by simp))) uX rel
  obtain ⟨_,u1D,ur1⟩:=high.moved_real_pin CM S hw rank above hf
    (S.marker HF (all _ (by simp))) (S.XE _ uX) rel
  have br:=zhu_window_baire_row CM S hw high dt orig.wo rd DZ real RX w1 b.rs b.baire
  let N0:=ZhuBgModel CM B.B
  let Z0:=ZhuBgZF CM B.B
  let E:=ZhuBgExt CM B.B
  let N1:=rt_model_l high.moved ⟨⟨w,high.movedw⟩⟩
  let u0:N0.Domain:=⟨u.val,u0D⟩
  let u1:N1.Domain:=⟨u.val,u1D⟩
  let q:N0.Domain:=⟨b.P0,B.B.qD⟩
  let r:N0.Domain:=⟨b.R0,B.B.rD⟩
  let H:=b.H.H
  have gen:=((B.B.source.generic_code_l I Z.1 B.B.transitive (ZF.modelsKP Z0) q r q H).mp B.B.gset).2
  obtain ⟨o,empty⟩:=KP.exists_empty (ZF.modelsKP Z0)
  have old:=zhu_stable_continuation_truth Z0 (u:=u0) B.omega empty B.heights B.product B.name gen
    cmp.e cmp.ground B.evaluated cmp.oldPair
  have same: B.B.e (cmp.e.map u0)=u1.val:=B.B.checks u0 (cmp.e.map u0) (cmp.ground u0)
  have mid:=cmp.sameSign (cmp.e.map u0) u1 same
  let ρ0:Env (rt_model_l high.old ⟨⟨w,high.oldw⟩⟩) 4:=
    ⟨fun i=>[⟨w,high.oldw⟩,⟨w,high.oldw⟩,cmp.oldOuter,u0].get i,fun _=>cmp.oldOuter⟩
  let τ1:Env N1 3:=
    ⟨fun i=>[⟨B.B.e B.value,cmp.rs⟩,cmp.movedDeck,u1].get i,fun _=>cmp.movedDeck⟩
  let ρN:Env N0 4:=⟨ρ0.bound,ρ0.free⟩
  have native:Formula.satisfies ρN zhuStableContinuationFormula↔
      ZhuStableContinuationQuery Z0 ⟨w,B.wD⟩ cmp.oldOuter u0:=
    zhuStableContinuationFormula_read Z0 ρN
  have outer:= (smem_formula_l I B.B.source ⟨⟨w,high.oldw⟩⟩ zhuStableContinuationFormula ρ0).trans native
  refine ⟨ρ0,τ1,?_,?_,outer.trans (old.trans mid)⟩
  · exact Fin.cases w0 (Fin.cases w0 (Fin.cases cmp.oldOuterRead (Fin.cases ur0 (fun i=>i.elim0))))
  · exact Fin.cases br (Fin.cases cmp.movedDeckRead (Fin.cases ur1 (fun i=>i.elim0)))

#print axioms zhu_actual_window_agreement
end UltimateL.RouteCol
