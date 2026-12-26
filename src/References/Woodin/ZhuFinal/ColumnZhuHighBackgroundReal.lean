import ColumnZhuReverseAllPrefixNames
import ColumnZhuHighProjection
import YesMetaZFC.Model.Forcing.Ground.RealGround
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 3500000

include CM in
/-- The actual function graph of the bounded native forcing read
is literally in the true transitive background extension. -/
theorem zhu_bg_fn_member
    {D Q R K w A y:M.Domain}(B:ZhuLowBackground CM D Q R K)(wd:M.mem w D)(ad:M.mem A D)
    (real:Fn0_d w w y)(code:Fn_bg_d D Q R Q w A K y):M.mem y B.Y:=by
  let N:=smdl_structure_l I (R:=B.T) B.source.1.2.1
  let NZ:=ZFC.models_zf_l B.native
  let Qn:N.Domain:=⟨Q,B.qD⟩
  let Rn:N.Domain:=⟨R,B.rD⟩
  let wn:N.Domain:=⟨w,wd⟩
  let An:N.Domain:=⟨A,ad⟩
  let G:=fun p:N.Domain=>M.mem p.val K
  let E:=extension_l N NZ Qn Rn Qn G
  have gen:=((B.source.generic_code_l I Z.1 B.transitive (ZF.modelsKP NZ)
    Qn Rn Qn K).mp B.gset).2
  have EZ:=preserves_zf_l B.order NZ gen
  have ni:Function.Injective (Subtype.val:N.Domain→M.Domain):=fun _ _ eq=>Subtype.ext eq
  have nf:=smem_full_l I B.source B.transitive
  have good:Fn_code_d Subtype.val Qn Rn Qn wn An G y:=
    (fn_bg_read_l I Z.1 B.source B.transitive NZ.1 Qn Rn Qn wn An K y).mp code
  obtain ⟨τ,j,v,value,base,fn,read⟩:=good.real_value_l (ZF.modelsKP Z) NZ Subtype.val ni nf B.order gen real
  have eq:=Fn_read_d.image_eq_l (ZF.modelsKP Z) (ZF.modelsKP EZ) B.e B.inj B.full nf
    (fun a=>B.checks a (j a) (base a)) fn (fn0_function_l (ZF.modelsKP Z) real).1.1 read
  exact eq ▸ B.range v

include CM in
/-- Read a true native generic in the actual ambient ground carrier.
This is the reverse of the high-rank generic restriction, with no
extra genericity over the ambient model. -/
theorem zhu_rt_gset_of_generic
    {D P R H:M.Domain}(tr:M.TransitiveSet D)
    (hn:Nonempty {x // M.mem x D})
    (NZ:(rt_model_l D hn).Models ZF)
    (pv:M.mem P D)(rv:M.mem R D)
    (hs:M.MemberSubset H P)
    (gen:Generic_d (rt_model_l D hn) ⟨P,pv⟩ ⟨R,rv⟩ ⟨P,pv⟩ (fun p=>M.mem p.val H)):
    Gset_d P R P D H:=by
  let N:=rt_model_l D hn
  let e:N.Domain→M.Domain:=Subtype.val
  have ei:Function.Injective e:=fun _ _ h=>Subtype.ext h
  have ef:∀a y,M.mem y (e a)↔∃b,N.mem b a∧e b=y:=fun a y=>⟨
    fun h=>⟨⟨y,tr a.val a.property y h⟩,h,rfl⟩,fun ⟨b,h,eq⟩=>eq ▸ h⟩
  let Pn:N.Domain:=⟨P,pv⟩
  let Rn:N.Domain:=⟨R,rv⟩
  let sub (p:M.Domain)(hp:M.mem p P):N.Domain:=⟨p,tr P pv p hp⟩
  have ent a b:=image_entry_iff_l e ei ef (KP.exists_pair (ZF.modelsKP NZ)) Z.1 a b Rn
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro p hp
    exact ⟨hs p hp,fun eq=>(gen.proper (sub p (hs p hp)) hp).2 (Subtype.ext eq)⟩
  · obtain ⟨p,hp⟩:=gen.inhabited
    exact ⟨p.val,hp⟩
  · intro p q hp hq pq
    exact gen.upward (sub p (hs p hp)) (sub q hq) hp hq
      ((ent (sub p (hs p hp)) (sub q hq)).mpr pq)
  · intro p q hp hq
    obtain ⟨r,rh,rp,rq⟩:=gen.directed (sub p (hs p hp)) (sub q (hs q hq)) hp hq
    exact ⟨r.val,rh,(ent r (sub p (hs p hp))).mp rp,(ent r (sub q (hs q hq))).mp rq⟩
  · intro p hp A ad dense
    let p0:=sub p (hs p hp)
    let A0:N.Domain:=⟨A,ad⟩
    have h:=(image_dense_set_kp_l Z.1 e ei ef (ZF.modelsKP NZ) (B:=Pn) (R:=Rn) (z:=Pn) (D:=A0) (p:=p0)).mp dense
    obtain ⟨q,qH,qA⟩:=gen.meets p0 hp A0 h
    exact ⟨q.val,qH,qA⟩

#print axioms zhu_bg_fn_member
#print axioms zhu_rt_gset_of_generic
end UltimateL.RouteCol
