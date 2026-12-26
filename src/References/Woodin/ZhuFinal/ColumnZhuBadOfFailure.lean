import ColumnZhuBadFamily
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 4000000

include Z in
theorem zhu_collapse_order {ω c X R N d Q T H B F j e L P U G:M.Domain}
    (hw:M.IsOmega ω) (src:Smem_d I c X R) (tr:M.TransitiveSet X)
    (cert:Zc_model_d I ω c X R)
    (collapse:Gh_collapse_d Z ω c X N d Q T H B F j e L P U G)
    (qo:Cond_order_d M Q T Q) :
    Cond_order_d M P U P := by
  let A:=smdl_structure_l I (R:=L) collapse.model.1.2.1
  let C:=smdl_structure_l I (R:=R) src.1.2.1
  let ZA:=ZFC.models_zf_l (collapse.theory.native_l I Z hw)
  let ZC:=ZFC.models_zf_l (cert.native_l I Z hw)
  have PX: M.mem Q X := collapse.embedding.1.1.output_mem_of_pairMember
    ((collapse.inverse_entries Q P).mpr collapse.conditions)
  have TX: M.mem T X := collapse.embedding.1.1.output_mem_of_pairMember
    ((collapse.inverse_entries T U).mpr collapse.order)
  let p:A.Domain:=⟨P,(collapse.collapse.function.bound_l collapse.conditions).2⟩
  let u:A.Domain:=⟨U,(collapse.collapse.function.bound_l collapse.order).2⟩
  let q:C.Domain:=⟨Q,PX⟩
  let t:C.Domain:=⟨T,TX⟩
  have iA:Function.Injective (Subtype.val:A.Domain→M.Domain):=fun _ _ h=>Subtype.ext h
  have iC:Function.Injective (Subtype.val:C.Domain→M.Domain):=fun _ _ h=>Subtype.ext h
  have fullA:=smem_full_l I collapse.model collapse.transitive
  have fullC:=smem_full_l I src tr
  have O : Cond_order_d C q t q:=image_cond_order_reflect_l (ZF.modelsKP ZC) Z.1 Subtype.val iC fullC qo
  obtain_dep ⟨f,el,vals⟩:=collapse.embedding.project_l I Z hw collapse.model.1 src.1
  have pq:f p=q:=by
    apply Subtype.ext
    exact collapse.embedding.1.1.1.2 _ _ _ (vals p) ((collapse.inverse_entries Q P).mpr collapse.conditions)
  have ut:f u=t:=by
    apply Subtype.ext
    exact collapse.embedding.1.1.1.2 _ _ _ (vals u) ((collapse.inverse_entries T U).mpr collapse.order)
  let ρ:Env A 3:=⟨fun i=>[p,u,p].get i,fun _=>p⟩
  let φ:=cond_order_m (.bound 0:Term 3) (.bound 1) (.bound 2)
  have cl:φ.FreeClosed:=cond_order_m_freeClosed _ _ _ rfl rfl rfl
  have read : Cond_order_d A p u p:=(cond_order_sat_l ZA.1 ρ _ _ _).mp
    ((el φ cl ρ).mpr (by
      apply (cond_order_sat_l ZC.1 (image_env_l f ρ) _ _ _).mpr
      change Cond_order_d C (f p) (f u) (f p)
      rw [pq,ut]; exact O))
  exact image_cond_order_l (ZF.modelsKP ZA) Z.1 Subtype.val iA fullA read

include Z in
theorem zhu_bad_of_failure {φ:Formula 1 4} (hc:φ.FreeClosed)
    {ω χ V X c R N d Q T H B F j e L P U G σ a D k V' x :M.Domain}
    (hw:M.IsOmega ω) (src:Smem_d I c X R) (tr:M.TransitiveSet X)
    (cert:Zc_model_d I ω c X R)
    (collapse:Gh_collapse_d Z ω c X N d Q T H B F j e L P U G)
    (qo:Cond_order_d M Q T Q) (χπ:Rd_entry_d χ k F) (vπ:Rd_entry_d V V' F)
    (hwB:M.mem ω B)
    (σ' a' τ' b' p':(smdl_structure_l I (R:=L) collapse.model.1.2.1).Domain)
    (σπ:Rd_entry_d σ σ'.val F) (aπ:Rd_entry_d a a'.val F)
    (bg:M.mem b'.val G) (pg:M.mem p'.val G)
    (s:Bool) (xf:Fn0_d ω ω x)
    (force:Qs_force_d (M:=smdl_structure_l I (R:=L) collapse.model.1.2.1) (vpQuerySign φ s)
      ⟨P,(collapse.collapse.function.bound_l collapse.conditions).2⟩
      ⟨U,(collapse.collapse.function.bound_l collapse.order).2⟩ σ' ⟨ω,hwB⟩ a' τ' b' p')
    (named:Fn_value_d (ZFC.models_zf_l (collapse.theory.native_l I Z hw))
      Subtype.val ⟨P,(collapse.collapse.function.bound_l collapse.conditions).2⟩
      ⟨U,(collapse.collapse.function.bound_l collapse.order).2⟩
      ⟨P,(collapse.collapse.function.bound_l collapse.conditions).2⟩ ⟨ω,hwB⟩ τ'
      (fun p=>M.mem p.val G) x)
    (wrong:¬ (if s then M.mem x D else ¬ M.mem x D)) :
    ZhuBadShell Z φ hc ω χ V X Q T σ a D N := by
  let A:=smdl_structure_l I (R:=L) collapse.model.1.2.1
  let ZA:=ZFC.models_zf_l (collapse.theory.native_l I Z hw)
  let p:A.Domain:=⟨P,(collapse.collapse.function.bound_l collapse.conditions).2⟩
  let u:A.Domain:=⟨U,(collapse.collapse.function.bound_l collapse.order).2⟩
  let w:A.Domain:=⟨ω,hwB⟩
  have O:=zhu_collapse_order Z hw src tr cert collapse qo
  have oi:Function.Injective (Subtype.val:A.Domain→M.Domain):=fun _ _ h=>Subtype.ext h
  have ofull:=smem_full_l I collapse.model collapse.transitive
  have opt:Cond_order_d A p u p:=image_cond_order_reflect_l (ZF.modelsKP ZA) Z.1 Subtype.val oi ofull O
  have gen:=((collapse.model.generic_code_l I Z.1 collapse.transitive (ZF.modelsKP ZA) p u p G).mp collapse.generic).2
  have sub : M.MemberSubset N X:=by
    intro n nN
    obtain_dep ⟨y,yB,ny⟩:=(fn0_function_l (ZF.modelsKP Z) collapse.collapse.function).2.2 n nN
    exact collapse.embedding.1.1.output_mem_of_pairMember ((collapse.inverse_entries n y).mpr ny)
  obtain ⟨g,gg⟩:=collapse.countable
  have counted:=ZF.exists_compositionInjection Z I (collapse.collapse.bijection_l (ZF.modelsKP Z)).1 gg
  obtain_dep ⟨_,_,ωπ,_⟩:=collapse.numbers_l Z hw src tr
  refine ⟨sub,counted,B,F,ω,k,V',P,U,σ'.val,a'.val,e,L,⟨collapse.transitive,collapse.collapse⟩,
    ωπ,χπ,vπ,collapse.conditions,collapse.order,σπ,aπ,collapse.transitive,collapse.model,collapse.theory,
    p.property,u.property,σ'.property,hwB,a'.property,O,G,b'.val,p'.val,τ'.val,x,b'.property,p'.property,τ'.property,
    collapse.generic,bg,pg,xf,(zhu_named_query_exact Z collapse.model collapse.transitive ZA p u w b' τ' opt gen bg).mpr named,?_⟩
  have signed:ZhuForceQuery (vpQuerySign φ s) (vpQuerySign_closed φ hc s) B P U σ'.val ω a'.val τ'.val b'.val p'.val :=
    (zhu_force_query_exact Z (vpQuerySign φ s) (vpQuerySign_closed φ hc s) collapse.model collapse.transitive ZA p u σ' w a' τ' b' p').mpr force
  cases s with
  | false => exact Or.inr ⟨signed,Classical.byContradiction (by simpa using wrong)⟩
  | true => exact Or.inl ⟨signed,by simpa using wrong⟩

#print axioms zhu_collapse_order
#print axioms zhu_bad_of_failure
end YesMetaZFC.SetTheory.Stationary
