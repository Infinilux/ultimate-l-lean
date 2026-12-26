import ColumnZhuPairSignUniqueness
import ColumnZhuNonstationaryProbeUnion
import ColumnZhuSmallSourceLift

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M:Structure.{0}} (CM:M.Models ZFC)
local_alias "Z"=>ZFC.models_zf_l CM
local_alias "I"=>kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 6000000

/-- The high model is the literal upper window of this exact small
probe, not an independent replacement source. -/
structure ZhuProbeHighData {φ:Formula 1 4} {hc:φ.FreeClosed}
    {w D lam α:M.Domain} (s:ZhuNonstationaryProbe CM φ hc w D lam α)
    (Vm a:M.Domain) where
  d : M.Domain
  RH : M.Domain
  j : M.Domain
  dst : Smem_d I d Vm RH
  trans : M.TransitiveSet Vm
  cert : Zc_model_d I w d Vm RH
  map : Smap_d I w s.c d s.X Vm j
  fix : ∀x,M.mem x s.V→Rd_entry_d x x j
  mapA : Rd_entry_d s.a a j
  sigmaV : M.mem s.σ.val s.V

/-- A particular real of the whole ground extension has the indicated
signed name in the actual upper window. The values of the literal
forcing conditions, omega and continuation packet are explicitly
identified. The selected name, in contrast, is allowed to move. -/
def ZhuProbeNamedSign {φ:Formula 1 4} {hc:φ.FreeClosed}
    {w D lam α Vm a:M.Domain} {s:ZhuNonstationaryProbe CM φ hc w D lam α}
    (hw:M.IsOmega w) (h:ZhuProbeHighData CM s Vm a) (G:M.Domain→Prop)
    {E:Structure.{0}} (i:M.Domain→E.Domain) (x:E.Domain) (sign:Bool):Prop :=
  let A:=smdl_structure_l I (R:=h.RH) h.dst.1.2.1
  let ZH:=ZFC.models_zf_l (h.cert.native_l I Z hw)
  ∃ p q σ ω a' τ b t:A.Domain,
    p.val=s.p.val ∧ q.val=s.q.val ∧ ω.val=w ∧ a'.val=a ∧
    (∀v,¬A.mem v σ) ∧
    Generic_d A p q p (G ∘ Subtype.val) ∧ G b.val ∧ G t.val ∧
    Qs_force_d (vpQuerySign φ sign) p q σ ω a' τ b t ∧
    Fn_value_d ZH (i ∘ Subtype.val) p q p ω τ (G ∘ Subtype.val) x

/-- A sign proved in the exact small window has a genuine accepted
signed name in the actual high window for the same whole-extension
real. This does not infer truth in an unrelated forcing model. -/
theorem zhu_probe_named_sign
    {φ:Formula 1 4} {hc:φ.FreeClosed} {w D lam α Vm a:M.Domain}
    (hw:M.IsOmega w) (s:ZhuNonstationaryProbe CM φ hc w D lam α)
    (h:ZhuProbeHighData CM s Vm a)
    {G:M.Domain→Prop} (gen:Generic_d M s.p.val s.q.val s.p.val G)
    {E:Structure.{0}} (i:M.Domain→E.Domain) (x:E.Domain)
    (sign:Bool)
    (τ:(smdl_structure_l I (R:=s.RX) s.src.1.2.1).Domain)
    (named:Fn_value_d (ZFC.models_zf_l (s.cert.native_l I Z hw))
      (i ∘ Subtype.val) s.p s.q s.p ⟨w,s.wx⟩ τ (G ∘ Subtype.val) x)
    (k:(smdl_structure_l I (R:=s.RX) s.src.1.2.1).Domain→
      (extension_l _ (ZFC.models_zf_l (s.cert.native_l I Z hw)) s.p s.q s.p (G ∘ Subtype.val)).Domain)
    (kg:∀v,Gval_d _ s.p s.q s.p (G ∘ Subtype.val) v (k v))
    {y z:(extension_l _ (ZFC.models_zf_l (s.cert.native_l I Z hw)) s.p s.q s.p (G ∘ Subtype.val)).Domain}
    (yv:Qval_d _ s.p s.q s.p (G ∘ Subtype.val) τ y)
    (zv:Qval_d _ s.p s.q s.p (G ∘ Subtype.val) s.σ z)
    (truth:Formula.satisfies (⟨fun t=>[z,k ⟨w,s.wx⟩,k ⟨s.a,s.ax⟩,y].get t,fun _=>z⟩:Env (extension_l _ (ZFC.models_zf_l (s.cert.native_l I Z hw)) s.p s.q s.p (G ∘ Subtype.val)) 4) (vpQuerySign φ sign)):
    ZhuProbeNamedSign CM hw h G i x sign := by
  let N:=smdl_structure_l I (R:=s.RX) s.src.1.2.1
  let NZ:=ZFC.models_zf_l (s.cert.native_l I Z hw)
  let H:=smdl_structure_l I (R:=h.RH) h.dst.1.2.1
  let HZ:=ZFC.models_zf_l (h.cert.native_l I Z hw)
  have O:Cond_order_d N s.p s.q s.p:=
    image_cond_order_reflect_l (ZF.modelsKP NZ) Z.1 Subtype.val
      (fun _ _ eq=>Subtype.ext eq) (smem_full_l I s.src s.tr) s.O
  have g:=gen.ground_pull_l (ZF.modelsKP NZ) Z.1 Subtype.val (fun _ _ eq=>Subtype.ext eq)
    (smem_full_l I s.src s.tr)
  obtain ⟨b,bg⟩:=g.inhabited
  obtain ⟨t,tg,force⟩:=(qs_truth_l NZ O g (vpQuerySign_closed φ hc sign) bg k kg zv yv).mpr truth
  have wV:=ZF.v_ordinal_mem_l I Z s.rankV s.above
  obtain ⟨f,el,rows,fq,ft,fw,g',fb,fp,forces,values⟩:=
    zhu_small_source_query_lift Z (vpQuerySign_closed φ hc sign) hw s.rankV s.src h.dst s.tr h.trans NZ HZ
      h.map h.fix s.p s.q s.σ ⟨w,s.wx⟩ ⟨s.a,s.ax⟩ τ b t s.pV s.qV wV O gen i bg tg force named
  have σeq:(f s.σ).val=s.σ.val:=
    h.map.1.1.1.2 _ _ _ (rows s.σ) (h.fix _ h.sigmaV)
  have aeq:(f ⟨s.a,s.ax⟩).val=a:=
    h.map.1.1.1.2 _ _ _ (rows ⟨s.a,s.ax⟩) h.mapA
  exact ⟨f s.p,f s.q,f s.σ,f ⟨w,s.wx⟩,f ⟨s.a,s.ax⟩,f τ,f b,f t,
    fq,ft,fw,aeq,fun v hv=>s.empty v.val (σeq ▸ (smem_member_l I h.dst.1 h.dst.2 v (f s.σ)).mp hv),
    g',fb,fp,forces,values⟩

#print axioms ZhuProbeNamedSign
#print axioms zhu_probe_named_sign
end UltimateL.RouteCol
