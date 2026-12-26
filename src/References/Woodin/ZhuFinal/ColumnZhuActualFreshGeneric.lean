import ColumnZhuActualRankCount

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 3400000
include CM

/-- A later actual ZFC stage in which the entire earlier ground Y is
counted contains a genuine Y-generic for ANY specified old forcing
condition. No recoding of a preselected external generic is used. -/
theorem zhu_actual_fresh_generic
    {Y U w Q R c : M.Domain} (yt : M.TransitiveSet Y) (yn : Nonempty {x // M.mem x Y})
    (CY : (rt_model_l Y yn).Models ZF) (ut : M.TransitiveSet U)
    (un : Nonempty {x // M.mem x U}) (CU : (rt_model_l U un).Models ZFC)
    (yu : M.mem Y U) (wu : M.mem w U) (hw : M.IsOmega w)
    (qY : M.mem Q Y) (rY : M.mem R Y)
    (O : Cond_order_d M Q R Q) (cq : M.mem c Q)
    (count : (rt_model_l U un).CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CU))) ⟨Y,yu⟩ ⟨w,wu⟩) :
    ∃ K,M.mem K U∧M.mem c K∧Gset_d Q R Q Y K := by
  let N := rt_model_l U un
  let NZ := ZFC.models_zf_l CU
  let J := kp_pair_l (ZF.modelsKP NZ)
  let i : N.Domain→M.Domain := Subtype.val
  have ii : Function.Injective i := fun _ _ eq=>Subtype.ext eq
  have ff : ∀ a z,M.mem z (i a)↔∃ b,N.mem b a∧i b=z :=
    fun a z=>⟨fun h=>⟨⟨z,ut a.val a.property z h⟩,h,rfl⟩,by rintro ⟨b,h,rfl⟩;exact h⟩
  let y : N.Domain := ⟨Y,yu⟩
  let ω : N.Domain := ⟨w,wu⟩
  let Q0 : N.Domain := ⟨Q,ut Y yu Q qY⟩
  let R0 : N.Domain := ⟨R,ut Y yu R rY⟩
  let c0 : N.Domain := ⟨c,ut Q Q0.property c cq⟩
  have NO : Cond_order_d N Q0 R0 Q0 := image_cond_order_reflect_l (ZF.modelsKP NZ) Z.1 i ii ff O
  obtain ⟨o,ho,_⟩ := KPi.exists_omega_l (ZF.models_kpi_l NZ)
  have oe := (image_omega_kp_l i ii ff NZ (ZF.modelsKP Z) ho).eq_l Z.1 hw
  have ow : N.IsOmega ω := (Subtype.ext oe : o=ω) ▸ ho
  have dc := ZFDC.dc_l (ZFC.models_zfdc_l CU) ow
  obtain ⟨f,fi⟩ := count
  obtain ⟨e,ef,eo⟩ := ZF.injection_retract_l J NZ fi (fun _ h=>h) (show N.mem Q0 y from qY)
  obtain ⟨D,dr⟩ := dense_family_l NZ Q0 R0 Q0
  obtainₛ A,ar := ⟪a∈y | a∈D⟫ using J
  obtain ⟨g,gf,zero,step⟩ := countable_run_l NZ NO ow dc ef (show N.mem c0 Q0 from cq)
  obtain ⟨H,hr,gen,_⟩ := sequence_filter_l NZ NO ow gf (D:=A)
    (fun n m p q nm np mq=>(step n m p q nm np mq).1) (by
      intro a ha
      have ay := ((ar a).mp ha).1
      obtain ⟨n,_,an⟩ := fi.1.2.2 a ay
      have ne := eo a n an
      have nw := ef.input_mem_of_pairMember ne
      obtain ⟨m,nm,mw⟩ := ow.1.2 n nw
      obtain ⟨p,_,np⟩ := gf.2.2 n nw
      obtain ⟨q,_,mq⟩ := gf.2.2 m mw
      exact ⟨m,q,mq,(step n m p q nm np mq).2 a ne ((dr a).mp ((ar a).mp ha).2)⟩)
  obtain ⟨z,ez,zw⟩ := ow.1.1
  have hC : N.mem c0 H := (hr c0).mpr ⟨cq,z,c0,zero z ez,NO.refl c0 cq⟩
  have ent := image_entry_iff_l i ii ff (KP.exists_pair (ZF.modelsKP NZ)) Z.1
  let P := rt_model_l Y yn
  let j : P.Domain→N.Domain := fun x=>⟨x.val,ut Y yu x.val x.property⟩
  have ji : Function.Injective j := fun a b eq=>Subtype.ext (congrArg (fun (z : N.Domain)=>z.val) eq)
  have jf : ∀ a z,N.mem z (j a)↔∃ b,P.mem b a∧j b=z := by
    intro a z
    constructor
    · intro h
      exact ⟨⟨z.val,yt a.val a.property z.val h⟩,h,Subtype.ext rfl⟩
    · rintro ⟨b,h,rfl⟩
      exact h
  let qP : P.Domain := ⟨Q,qY⟩
  let rP : P.Domain := ⟨R,rY⟩
  have OP : Cond_order_d P qP rP qP := image_cond_order_reflect_l (ZF.modelsKP CY) NZ.1 j ji jf NO
  have gd : Generic_d P qP rP qP (fun p=>N.mem (j p) H) :=
    Gset_d.ground_global_kp_l NZ.1 j ji jf (ZF.modelsKP CY) OP
      (fun a ad=>(ar (j a)).mpr ⟨a.property,(dr (j a)).mpr
        (image_global_dense_kp_l NZ.1 j ji jf (ZF.modelsKP CY) ad)⟩) gen
  refine ⟨H.val,H.property,hC,?_,?_,?_,?_,?_⟩
  · intro p ph
    let a : N.Domain := ⟨p,ut H.val H.property p ph⟩
    have x := gen.proper a ph
    exact ⟨x.1,fun eq=>x.2 (Subtype.ext eq)⟩
  · obtain ⟨a,ha⟩:=gen.inhabited
    exact ⟨a.val,ha⟩
  · intro p q hp hq pq
    let a : N.Domain := ⟨p,ut H.val H.property p hp⟩
    let b : N.Domain := ⟨q,ut Q Q0.property q hq⟩
    exact gen.upward a b hp hq ((ent a b R0).mpr pq)
  · intro p q hp hq
    let a : N.Domain := ⟨p,ut H.val H.property p hp⟩
    let b : N.Domain := ⟨q,ut H.val H.property q hq⟩
    obtain ⟨r,rH,ra,rb⟩ := gen.directed a b hp hq
    exact ⟨r.val,rH,(ent r a R0).mp ra,(ent r b R0).mp rb⟩
  · intro p hp a ay dense
    let p0 : N.Domain := ⟨p,ut H.val H.property p hp⟩
    let pP : P.Domain := ⟨p,yt Q qY p (gen.proper p0 hp).1⟩
    let aP : P.Domain := ⟨a,ay⟩
    let iP : P.Domain→M.Domain := Subtype.val
    have iPi : Function.Injective iP := fun _ _ eq=>Subtype.ext eq
    have iPf : ∀ x z,M.mem z (iP x)↔∃ b,P.mem b x∧iP b=z :=
      fun x z=>⟨fun h=>⟨⟨z,yt x.val x.property z h⟩,h,rfl⟩,by rintro ⟨b,h,rfl⟩;exact h⟩
    have ep := image_entry_iff_l iP iPi iPf (KP.exists_pair (ZF.modelsKP CY)) Z.1
    have loc : Dense_d P qP rP qP (fun r=>P.mem r aP) pP := by
      intro q hq
      obtain ⟨r,hr,ra⟩ := dense q.val ⟨hq.1,fun eq=>hq.2.1 (Subtype.ext eq),(ep q pP rP).mp hq.2.2⟩
      let r0 : P.Domain := ⟨r,yt Q qY r hr.1⟩
      exact ⟨r0,⟨hr.1,fun eq=>hr.2.1 (congrArg (fun (z : P.Domain)=>z.val) eq),(ep r0 q rP).mpr hr.2.2⟩,ra⟩
    obtain ⟨r,rH,ra⟩ := gd.meets pP hp aP loc
    exact ⟨r.val,rH,ra⟩

#print axioms zhu_actual_fresh_generic
end UltimateL.RouteCol
