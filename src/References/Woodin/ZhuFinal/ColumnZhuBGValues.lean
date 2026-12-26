import ColumnZhuBackgroundGroundFix

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 3000000

/-- A single true low background and literal graph of ALL its native
name values. The background is not replaced by external name classes. -/
structure ZhuBGValues (D Q R K : M.Domain) where
  base : ZhuLowBackground CM D Q R K
  A : M.Domain
  P : M.Domain
  F : M.Domain
  inside : M.MemberSubset A D
  names : ∀ t : (smdl_structure_l I (R:=base.T) base.source.1.2.1).Domain,
    M.mem t.val A↔Name_d (smdl_structure_l I (R:=base.T) base.source.1.2.1) ⟨Q,base.qD⟩ t
  edges : Nv_edges_d K A P
  valuation : Wc_map_d A P base.Y F
  values : ∀ t x,Qval_d (smdl_structure_l I (R:=base.T) base.source.1.2.1)
    ⟨Q,base.qD⟩ ⟨R,base.rD⟩ ⟨Q,base.qD⟩ (fun p=>M.mem p.val K) t x →
      Rd_entry_d t.val (base.e x) F

theorem zhu_bg_values {D Q R K : M.Domain} (raw : ZhuLowBackground CM D Q R K) :
    Nonempty (ZhuBGValues CM D Q R K) := by
  obtain ⟨A,P,Y,F,inside,names,ed,ev,e,inj,range,onto,full,values⟩ :=
    zhu_background_value_table CM raw.source raw.transitive (ZFC.models_zf_l raw.native) raw.order raw.gset
  have checks := zhu_background_ground_fixed CM raw.source raw.transitive raw.native raw.order raw.gset names ed ev e values
  let base : ZhuLowBackground CM D Q R K := {
    c:=raw.c,T:=raw.T,source:=raw.source,transitive:=raw.transitive,native:=raw.native,
    qD:=raw.qD,rD:=raw.rD,order:=raw.order,gset:=raw.gset,
    Y:=Y,Ytr:=ev.transitive,e:=e,range:=range,inj:=inj,full:=full,checks:=checks,onto:=onto }
  exact ⟨{base:=base,A:=A,P:=P,F:=F,inside:=inside,names:=names,edges:=ed,valuation:=ev,values:=values}⟩

theorem ZhuBGValues.support_read {D Q R K : M.Domain} (C : ZhuBGValues CM D Q R K)
    {S : M.Domain} (sd : M.mem S D) (supp : Supp_d M Q S) :
    M.MemberSubset S C.A ∧
      (∀ t,M.mem t S→∀ u p,M.mem p K→Rd_entry_d u p t→M.mem u S) := by
  let B := C.base
  let N := smdl_structure_l I (R:=B.T) B.source.1.2.1
  let J := ZF.modelsKP (ZFC.models_zf_l B.native)
  have i : Function.Injective (Subtype.val : N.Domain→M.Domain) := fun _ _ eq=>Subtype.ext eq
  have f := smem_full_l I B.source B.transitive
  let s : N.Domain := ⟨S,sd⟩
  have ns : Supp_d N ⟨Q,B.qD⟩ s := (image_supp_l J Z.1 Subtype.val i f).mpr supp
  refine ⟨?_,?_⟩
  · intro t ts
    let tN : N.Domain := ⟨t,B.transitive S sd t ts⟩
    exact (C.names tN).mpr ⟨s,(image_member_l Subtype.val i f).mp ts,ns⟩
  · intro t ts u p _ ut
    exact (supp_entry_l M supp ts ut).1

theorem ZhuBGValues.value_mem {D Q R K : M.Domain} (C : ZhuBGValues CM D Q R K)
    {S τ y : M.Domain} (sd : M.mem S D) (supp : Supp_d M Q S)
    (v : Nv_value_d K S τ y) : M.mem y C.base.Y := by
  obtain ⟨sa,cl⟩ := C.support_read CM sd supp
  exact (C.valuation.function.bound_l (zhu_background_name_restrict CM C.edges C.valuation sa cl v)).2

theorem ZhuBGValues.mem_value {D Q R K : M.Domain} (C : ZhuBGValues CM D Q R K)
    {y : M.Domain} (hy : M.mem y C.base.Y) :
    ∃ S τ,M.mem S D∧M.mem τ S∧Supp_d M Q S∧Nv_value_d K S τ y := by
  let B := C.base
  let N := smdl_structure_l I (R:=B.T) B.source.1.2.1
  let J := ZF.modelsKP (ZFC.models_zf_l B.native)
  have i : Function.Injective (Subtype.val : N.Domain→M.Domain) := fun _ _ eq=>Subtype.ext eq
  have f := smem_full_l I B.source B.transitive
  obtain ⟨x,xy⟩ := B.onto y hy
  obtain ⟨t,nt,tv⟩ := value_name_l x
  obtain ⟨s,ts,ss⟩ := nt
  have supp : Supp_d M Q s.val := (image_supp_l J Z.1 Subtype.val i f).mp ss
  have ts' := (image_member_l Subtype.val i f).mpr ts
  obtain ⟨P,Y,F,ed,ev⟩ := nv_eval_exists_l Z K s.val
  obtain ⟨z,zY,tz⟩ := ev.function.2.1 t.val ts'
  have val : Nv_value_d K s.val t.val z := ⟨ts',P,Y,F,ed,ev,tz⟩
  obtain ⟨sa,cl⟩ := C.support_read CM s.property supp
  have za := zhu_background_name_restrict CM C.edges C.valuation sa cl val
  have ya := C.values t x tv
  have eq := C.valuation.function.2.2 t.val (sa _ ts') z (C.valuation.function.bound_l za).2 (B.e x) (B.range x) za ya
  exact ⟨s.val,t.val,s.property,ts',supp,(eq.trans xy) ▸ val⟩

#print axioms zhu_bg_values
#print axioms ZhuBGValues.support_read
#print axioms ZhuBGValues.value_mem
#print axioms ZhuBGValues.mem_value
end UltimateL.RouteCol
