import ColumnZhuCapturedBadMarked
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "I"=>kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 4000000

/-- Exact semantic unpacking of a bad witness at a tower seed.
The original τ is preserved in both its actual forcing certificate
and its actual real value. No external well-foundedness is used. -/
theorem zhu_bad_marked_witness_read {φ:Formula 1 4} (hc:φ.FreeClosed)
    {B e L w Q T σ a D G x:M.Domain} (hw:M.IsOmega w)
    (bad:ZhuBadMarkedWitness Z φ hc B e L w Q T σ a D G x) :
    ∃ src:Smem_d I e B L,∃ _tr:M.TransitiveSet B,∃ cert:Zc_model_d I w e B L,
      let N:=smdl_structure_l I (R:=L) src.1.2.1
      let ZN:=ZFC.models_zf_l (cert.native_l I Z hw)
      ∃ (q t r u a₀:N.Domain),q.val=Q∧t.val=T∧r.val=σ∧u.val=w∧a₀.val=a∧
      ∃ _O:Cond_order_d N q t q,
      ∃ _gen:Generic_d N q t q (fun p=>M.mem p.val G),
      ∃ (b p τ:N.Domain) (s:Bool),
        M.mem b.val G∧M.mem p.val G∧Fn0_d w w x∧
        Qs_force_d (vpQuerySign φ s) q t r u a₀ τ b p∧
        Fn_value_d ZN Subtype.val q t q u τ (fun p=>M.mem p.val G) x∧
        ¬ (if s then M.mem x D else ¬M.mem x D) := by
  obtain_dep ⟨tr,src,cert,qB,tB,rB,wB,aB,order,b,p,τ,bB,pB,τB,g,bg,pg,xf,named,sgn⟩:=bad
  let N:=smdl_structure_l I (R:=L) src.1.2.1
  let ZN:=ZFC.models_zf_l (cert.native_l I Z hw)
  let q:N.Domain:=⟨Q,qB⟩
  let t:N.Domain:=⟨T,tB⟩
  let r:N.Domain:=⟨σ,rB⟩
  let u:N.Domain:=⟨w,wB⟩
  let a₀:N.Domain:=⟨a,aB⟩
  let b₀:N.Domain:=⟨b,bB⟩
  let p₀:N.Domain:=⟨p,pB⟩
  let τ₀:N.Domain:=⟨τ,τB⟩
  have O:Cond_order_d N q t q:=image_cond_order_reflect_l (ZF.modelsKP ZN) Z.1 Subtype.val
    (fun _ _ h=>Subtype.ext h) (smem_full_l I src tr) order
  have gen:=((src.generic_code_l I Z.1 tr (ZF.modelsKP ZN) q t q G).mp g).2
  have nv:Fn_value_d ZN Subtype.val q t q u τ₀ (fun p=>M.mem p.val G) x:=
    (zhu_named_query_exact Z src tr ZN q t u b₀ τ₀ O gen bg).mp named
  refine ⟨src,tr,cert,q,t,r,u,a₀,rfl,rfl,rfl,rfl,rfl,O,gen,b₀,p₀,τ₀,?_⟩
  rcases sgn with ⟨pos,no⟩|⟨neg,yes⟩
  · exact ⟨true,bg,pg,xf,(zhu_force_query_exact Z (vpQuerySign φ true) (vpQuerySign_closed φ hc true) src tr ZN q t r u a₀ τ₀ b₀ p₀).mp pos,nv,no⟩
  · exact ⟨false,bg,pg,xf,(zhu_force_query_exact Z (vpQuerySign φ false) (vpQuerySign_closed φ hc false) src tr ZN q t r u a₀ τ₀ b₀ p₀).mp neg,nv,fun h=>h yes⟩

#print axioms zhu_bad_marked_witness_read
end YesMetaZFC.SetTheory.Stationary
