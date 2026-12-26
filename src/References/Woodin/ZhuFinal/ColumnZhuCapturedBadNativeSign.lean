import ColumnZhuCapturedSignedTruth
import ColumnZhuCapturedBadActualFull
import ColumnZhuSmallProbeFormation

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M:Structure.{0}} (CM:M.Models ZFC)
local_alias "Z"=>ZFC.models_zf_l CM
local_alias "I"=>kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 8000000
set_option maxRecDepth 7000

/-- The selected genuine bad local generic gives an actual opposite
continuation sign in the extension of the old high model. The
literal real and all ground packet coordinates have explicit reads;
this transfers only the original signed query and its actual name. -/
theorem zhu_captured_bad_native_sign
    {w η C A D lam α χ Vχ Vδ Vm a:M.Domain} {Φ:List Lr_formula}
    (S:ZhuFiniteAdequateCapture CM w η C A Φ)
    (hw:M.IsOmega w) (rχ:V_d I χ Vχ) (wχ:M.mem w χ)
    (s:ZhuSmallProbeDraft CM w D lam α χ Vχ Vδ Vm a)
    (high:ZhuHighRankPair CM S Vm) (vmtr:M.TransitiveSet Vm)
    {B V0 Q T σ a0 bcode L G x:M.Domain}
    (Hdata:ZhuBGValues CM high.old Q T G)
    (jX:M.mem s.j S.X)
    (xe:Rd_entry_d s.X B S.F0) (ve:Rd_entry_d Vχ V0 S.F0)
    (we:Rd_entry_d w w S.F0)
    (qe:Rd_entry_d s.p.val Q S.F0) (te:Rd_entry_d s.q.val T S.F0)
    (se:Rd_entry_d s.σ.val σ S.F0) (ae:Rd_entry_d s.a0 a0 S.F0)
    (bad:ZhuBadMarkedWitness Z zhuStableContinuationFormula zhuStableContinuationFormula_closed
      B bcode L w Q T σ a0 D G x):
    let H:=smdl_structure_l I (R:=Hdata.base.T) Hdata.base.source.1.2.1
    let HZ:=ZFC.models_zf_l Hdata.base.native
    let E:=extension_l H HZ ⟨Q,Hdata.base.qD⟩ ⟨T,Hdata.base.rD⟩ ⟨Q,Hdata.base.qD⟩ (fun p=>M.mem p.val G)
    let gen:=((Hdata.base.source.generic_code_l I Z.1 Hdata.base.transitive (ZF.modelsKP HZ)
      ⟨Q,Hdata.base.qD⟩ ⟨T,Hdata.base.rD⟩ ⟨Q,Hdata.base.qD⟩ G).mp Hdata.base.gset).2
    ∃ j:H.Domain→E.Domain,∃ y:E.Domain,∃ aH:H.Domain,
      (∀ c,Gval_d H ⟨Q,Hdata.base.qD⟩ ⟨T,Hdata.base.rD⟩ ⟨Q,Hdata.base.qD⟩
        (fun p=>M.mem p.val G) c (j c))∧
      Hdata.base.e y=x∧Rd_entry_d a aH.val S.F0∧
      ¬(ZhuStableContinuationQuery (preserves_zf_l Hdata.base.order HZ gen)
        (j ⟨w,high.oldw⟩) (j aH) y↔M.mem x D) := by
  dsimp only
  obtain ⟨src,bt,cert,q,t,r,u,aB,qQ,tT,rS,uw,aA,O,g0,b,p,τ,sign,bg,pg,xf,force,named,wrong⟩:=
    zhu_bad_marked_witness_read Z zhuStableContinuationFormula_closed hw bad
  let H:=smdl_structure_l I (R:=Hdata.base.T) Hdata.base.source.1.2.1
  let HZ:=ZFC.models_zf_l Hdata.base.native
  let N:=smdl_structure_l I (R:=L) src.1.2.1
  let NZ:=ZFC.models_zf_l (cert.native_l I Z hw)
  let X:=smdl_structure_l I (R:=s.RX) s.src.1.2.1
  let Y:=smdl_structure_l I (R:=s.RH) s.dst.1.2.1
  obtain ⟨f0,el0,rows⟩:=s.sourceMap.project_l I Z hw s.src.1 s.dst.1
  let xn:Nonempty {v // M.mem v s.X}:=X.nonempty
  let yn:Nonempty {v // M.mem v Vm}:=Y.nonempty
  let f:(rt_model_l s.X xn).Domain→(rt_model_l Vm yn).Domain:=f0
  have el:Pe_d f:=by
    intro n φ cl ρ
    let ρ0:Env X n:=⟨ρ.bound,ρ.free⟩
    exact (smem_formula_l I s.src xn φ ρ).trans
      ((el0 φ cl ρ0).trans (smem_formula_l I s.dst yn φ (image_env_l f ρ)).symm)
  have ffix (v:(rt_model_l s.X xn).Domain) (hv:M.mem v.val Vχ):(f v).val=v.val:=
    s.sourceMap.1.1.1.2 _ _ _ (rows v) (s.fix v.val hv)
  obtain ⟨g,ge,gr⟩:=zhu_captured_native_map CM S hw s.tr vmtr xn yn src Hdata.base.source xe high.oldEdge
    jX (fn0_of_function_l (ZF.modelsKP Z) s.sourceMap.1.1) f el rows
  have fix (v:N.Domain) (hv:M.mem v.val V0):(g v).val=v.val:=
    zhu_captured_native_fixed CM S xn yn src Hdata.base.source xe f ffix g gr ve v hv
  have qV:M.mem q.val V0:=qQ ▸ (S.F0iso.member s.p.val Vχ Q V0 qe ve).mp s.pV
  have tV:M.mem t.val V0:=tT ▸ (S.F0iso.member s.q.val Vχ T V0 te ve).mp s.qV
  have wV:M.mem u.val V0:=uw ▸ (S.F0iso.member w Vχ w V0 we ve).mp (ZF.v_ordinal_mem_l I Z rχ wχ)
  have rV:M.mem r.val V0:=rS ▸ (S.F0iso.member s.σ.val Vχ σ V0 se ve).mp s.σV
  have v0tr:M.TransitiveSet V0:=by
    intro z zv y yz
    have vW: M.mem V0 S.W0:=(S.F0iso.function.bound_l ve).2
    obtain ⟨tz,tze⟩:=S.F0iso.onto z (S.W0tr _ vW _ zv)
    obtain ⟨ty,tye⟩:=S.F0iso.onto y (S.W0tr _ (S.W0tr _ vW _ zv) _ yz)
    exact (S.F0iso.member ty Vχ y V0 tye ve).mp
      (v_transitive_l I rχ tz ((S.F0iso.member tz Vχ z V0 tze ve).mpr zv) ty
        ((S.F0iso.member ty tz y z tye tze).mpr yz))
  have fixp (v:N.Domain) (hv:N.mem v q):(g v).val=v.val:=
    fix v (v0tr q.val qV v.val ((smem_member_l I src.1 src.2 v q).mp hv))
  have fixn (v:N.Domain) (hv:N.mem v u):(g v).val=v.val:=
    fix v (v0tr u.val wV v.val ((smem_member_l I src.1 src.2 v u).mp hv))
  have fixQ:=fix q qV
  have fixT:=fix t tV
  have fixw:=fix u wV
  have wr:g u=⟨w,high.oldw⟩:=Subtype.ext (fixw.trans uw)
  have arow:Rd_entry_d a (g aB).val S.F0:=by
    have fa:(f ⟨s.a0,s.aX⟩).val=a:=
      s.sourceMap.1.1.1.2 _ _ _ (rows ⟨s.a0,s.aX⟩) s.mapA
    have ha:=gr ⟨s.a0,s.aX⟩ aB (aA ▸ ae)
    exact fa ▸ ha
  have sempty:∀y,¬ M.mem y σ:=by
    intro y hy
    obtain ⟨z,ze⟩:=S.F0iso.onto y (S.W0tr _ (S.F0iso.function.bound_l se).2 _ hy)
    exact s.empty z ((S.F0iso.member z s.σ.val y σ ze se).mpr hy)
  have sn:Name_d H ⟨Q,Hdata.base.qD⟩ (g r):=
    name_empty_l H (KP.exists_pair (ZF.modelsKP HZ)) _ _
      (fun v hv=>sempty v.val ((fix r rV).trans rS ▸ (smem_member_l I Hdata.base.source.1 Hdata.base.source.2 v (g r)).mp hv))
  obtain ⟨j,y,z,ground,real,truth⟩:=zhu_captured_signed_truth CM src bt NZ Hdata
    (vpQuerySign_closed _ zhuStableContinuationFormula_closed sign) q t u r aB τ b p g ge qQ tT
    fixQ fixT fixw fixp fixn O g0 (uw.symm ▸ xf) bg pg sn force named
  refine ⟨j,y,g aB,ground,real,arow,?_⟩
  intro agree
  let E:=extension_l H HZ ⟨Q,Hdata.base.qD⟩ ⟨T,Hdata.base.rD⟩ ⟨Q,Hdata.base.qD⟩ (fun p=>M.mem p.val G)
  let ρ:Env E 4:=⟨fun i=>[z,j (g u),j (g aB),y].get i,fun _=>z⟩
  have read:=zhuStableContinuationFormula_read
    (preserves_zf_l Hdata.base.order HZ ((Hdata.base.source.generic_code_l I Z.1 Hdata.base.transitive
      (ZF.modelsKP HZ) ⟨Q,Hdata.base.qD⟩ ⟨T,Hdata.base.rD⟩ ⟨Q,Hdata.base.qD⟩ G).mp Hdata.base.gset).2)
    ρ
  change Formula.satisfies ρ zhuStableContinuationFormula↔ZhuStableContinuationQuery _ (j (g u)) (j (g aB)) y at read
  rw [wr] at read
  cases sign
  · have no:¬Formula.satisfies ρ zhuStableContinuationFormula:=
      (Formula.satisfies_neg_iff ..).mp (by simpa only [vpQuerySign, Bool.false_eq_true, ite_false] using truth)
    exact wrong (fun yes=>no (read.mpr (agree.mpr yes)))
  · have yes:Formula.satisfies ρ zhuStableContinuationFormula:=by simpa only [vpQuerySign, ite_true] using truth
    exact wrong (agree.mp (read.mp yes))

#print axioms zhu_captured_bad_native_sign
end UltimateL.RouteCol
