import ColumnZhuRpRelativeClosure
import UBPointedPosetAbsolute

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Internal LargeCardinal Stationary Descriptive
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
variable {N : Structure.{0}} (NZ : N.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP NZ)
local_alias "ext" => YesMetaZFC.Model.Forcing.Internal.extension_l
set_option maxHeartbeats 5000000

/-- Two genuine symmetric reals lie in a common actual bounded prefix.
A canonical relative-degree join inside that prefix is a symmetric
real; the relative constructible reductions ascend via the full map. -/
theorem zhu_Rp_relative_join
    {ω η P R W : N.Domain} (hw : N.IsOmega ω)
    (fa : N.IsSetFunctionFromTo I η ω W) (prod : Fp_product_d NZ ω η P R)
    {G : N.Domain→Prop} (g : Generic_d N P R P G)
    (j : N.Domain→(ext N NZ P R P G).Domain)
    (jg : ∀ a,Gval_d N P R P G a (j a))
    {z : N.Domain} {c b : (ext N NZ P R P G).Domain}
    (cp : Rp_value_d NZ ω η P R G c) (bp : Rp_value_d NZ ω η P R G b) :
    ∃ u,Rp_value_d NZ ω η P R G u∧RelLe (j z) c u∧RelLe (j z) b u := by
  let E := ext N NZ P R P G
  have EZ := preserves_zf_l (prod.order_l NZ) NZ g
  obtain ⟨n,C,S,t,hn,st,k,kg,τ,cv,tc,ct,cr⟩ := cp
  obtain ⟨m,D,T,a,hm,st',l,lg,σ,bv,sb,bs,br⟩ := bp
  rcases (hw.isOrdinal (ZF.modelsKP NZ)).wellOrder.linear.compare n hn m hm with eq|lt|gt
  · have sub : N.MemberSubset n m := fun i hi=>(eq i).mp hi
    -- choose the second canonical prefix, padding the first name
    let H := fun p=>N.mem p D∧G p
    let X := ext N NZ D T D H
    obtain ⟨small,e,ei,ef,keep,base⟩ := st'.stage.extension_l NZ prod hw hm fa g
    have XZ := preserves_zf_l (st'.stage.order_l NZ) NZ small
    let f : FullMap X E := ⟨e,ei,ef⟩
    have commute x : e (l x)=j x := (base x (l x) (lg x)).unique_l (prod.order_l NZ) NZ g (jg x)
    obtain ⟨cname,cn,ct'⟩ := st.stage.name_extend_l NZ hw hn hm fa prod st'.stage sub g (qval_name_l tc) ct
    obtain ⟨cv',cvv⟩ := name_value_l (R:=T) (z:=D) (U:=H) cn
    have ec : e cv'=c := qval_unique_l (keep cv' cname cvv) ct'
    have eb : e bv=b := qval_unique_l (keep bv σ sb) bs
    have fcr := Rp_value_d.function_l NZ hw fa prod g j jg (show Rp_value_d NZ ω η P R G c from ⟨n,C,S,t,hn,st,k,kg,τ,cv,tc,ct,cr⟩)
    have cx : Fn0_d (l ω) (l ω) cv' := (zhu_full_fn0_iff XZ EZ e ei ef).mpr (commute ω ▸ ec ▸ fcr)
    obtain ⟨p,hp⟩ := small.inhabited
    obtain ⟨k0,kc,kf,ki⟩ := check_map_l (st'.stage.order_l NZ) NZ small hp
    have same := ((gval_check_map_l (st'.stage.order_l NZ) NZ small hp k0 kc ω (k0 ω)).mpr rfl).unique_l (st'.stage.order_l NZ) NZ small (lg ω)
    have w0 : X.IsOmega (l ω) := same ▸ image_omega_kp_l k0 ki kf NZ (ZF.modelsKP XZ) hw
    obtain ⟨R0,real0⟩ := baire_exists_l (kp_pair_l (ZF.modelsKP XZ)) XZ w0
    obtain ⟨u,ur,cu,bu⟩ := rel_le_canonical_pair XZ (S:=l z) real0
      ((real0.2 cv').mpr (fn0_function_l (ZF.modelsKP XZ) cx)) ((real0.2 bv).mpr (fn0_function_l (ZF.modelsKP XZ) br))
    obtain ⟨v,_,vv⟩ := value_name_l u
    have rp : Rp_value_d NZ ω η P R G (e u) := ⟨m,D,T,a,hm,st',l,lg,v,u,vv,keep u v vv,fn0_of_function_l (ZF.modelsKP XZ) ((real0.2 u).mp ur)⟩
    have ords := zhu_prefix_all_ordinals NZ hw fa prod hm st'.stage g e base
    exact ⟨e u,rp,commute z ▸ ec ▸ (vp_rel_image_iff EZ XZ f ords).mp cu,commute z ▸ eb ▸ (vp_rel_image_iff EZ XZ f ords).mp bu⟩
  · have sub := (hw.members_areOrdinals (ZF.modelsKP NZ) m hm).transitive n lt
    let H := fun p=>N.mem p D∧G p
    let X := ext N NZ D T D H
    obtain ⟨small,e,ei,ef,keep,base⟩ := st'.stage.extension_l NZ prod hw hm fa g
    have XZ := preserves_zf_l (st'.stage.order_l NZ) NZ small
    let f : FullMap X E := ⟨e,ei,ef⟩
    have commute x : e (l x)=j x := (base x (l x) (lg x)).unique_l (prod.order_l NZ) NZ g (jg x)
    obtain ⟨cname,cn,ct'⟩ := st.stage.name_extend_l NZ hw hn hm fa prod st'.stage sub g (qval_name_l tc) ct
    obtain ⟨cv',cvv⟩ := name_value_l (R:=T) (z:=D) (U:=H) cn
    have ec : e cv'=c := qval_unique_l (keep cv' cname cvv) ct'
    have eb : e bv=b := qval_unique_l (keep bv σ sb) bs
    have fcr := Rp_value_d.function_l NZ hw fa prod g j jg (show Rp_value_d NZ ω η P R G c from ⟨n,C,S,t,hn,st,k,kg,τ,cv,tc,ct,cr⟩)
    have cx : Fn0_d (l ω) (l ω) cv' := (zhu_full_fn0_iff XZ EZ e ei ef).mpr (commute ω ▸ ec ▸ fcr)
    obtain ⟨p,hp⟩ := small.inhabited
    obtain ⟨k0,kc,kf,ki⟩ := check_map_l (st'.stage.order_l NZ) NZ small hp
    have same := ((gval_check_map_l (st'.stage.order_l NZ) NZ small hp k0 kc ω (k0 ω)).mpr rfl).unique_l (st'.stage.order_l NZ) NZ small (lg ω)
    have w0 : X.IsOmega (l ω) := same ▸ image_omega_kp_l k0 ki kf NZ (ZF.modelsKP XZ) hw
    obtain ⟨R0,real0⟩ := baire_exists_l (kp_pair_l (ZF.modelsKP XZ)) XZ w0
    obtain ⟨u,ur,cu,bu⟩ := rel_le_canonical_pair XZ (S:=l z) real0
      ((real0.2 cv').mpr (fn0_function_l (ZF.modelsKP XZ) cx)) ((real0.2 bv).mpr (fn0_function_l (ZF.modelsKP XZ) br))
    obtain ⟨v,_,vv⟩ := value_name_l u
    have rp : Rp_value_d NZ ω η P R G (e u) := ⟨m,D,T,a,hm,st',l,lg,v,u,vv,keep u v vv,fn0_of_function_l (ZF.modelsKP XZ) ((real0.2 u).mp ur)⟩
    have ords := zhu_prefix_all_ordinals NZ hw fa prod hm st'.stage g e base
    exact ⟨e u,rp,commute z ▸ ec ▸ (vp_rel_image_iff EZ XZ f ords).mp cu,commute z ▸ eb ▸ (vp_rel_image_iff EZ XZ f ords).mp bu⟩
  · have sub := (hw.members_areOrdinals (ZF.modelsKP NZ) n hn).transitive m gt
    let H := fun p=>N.mem p C∧G p
    let X := ext N NZ C S C H
    obtain ⟨small,e,ei,ef,keep,base⟩ := st.stage.extension_l NZ prod hw hn fa g
    have XZ := preserves_zf_l (st.stage.order_l NZ) NZ small
    let f : FullMap X E := ⟨e,ei,ef⟩
    have commute x : e (k x)=j x := (base x (k x) (kg x)).unique_l (prod.order_l NZ) NZ g (jg x)
    obtain ⟨bname,bn,bs'⟩ := st'.stage.name_extend_l NZ hw hm hn fa prod st.stage sub g (qval_name_l sb) bs
    obtain ⟨bv',bvv⟩ := name_value_l (R:=S) (z:=C) (U:=H) bn
    have ec : e cv=c := qval_unique_l (keep cv τ tc) ct
    have eb : e bv'=b := qval_unique_l (keep bv' bname bvv) bs'
    have fbr := Rp_value_d.function_l NZ hw fa prod g j jg (show Rp_value_d NZ ω η P R G b from ⟨m,D,T,a,hm,st',l,lg,σ,bv,sb,bs,br⟩)
    have bx : Fn0_d (k ω) (k ω) bv' := (zhu_full_fn0_iff XZ EZ e ei ef).mpr (commute ω ▸ eb ▸ fbr)
    obtain ⟨p,hp⟩ := small.inhabited
    obtain ⟨k0,kc,kf,ki⟩ := check_map_l (st.stage.order_l NZ) NZ small hp
    have same := ((gval_check_map_l (st.stage.order_l NZ) NZ small hp k0 kc ω (k0 ω)).mpr rfl).unique_l (st.stage.order_l NZ) NZ small (kg ω)
    have w0 : X.IsOmega (k ω) := same ▸ image_omega_kp_l k0 ki kf NZ (ZF.modelsKP XZ) hw
    obtain ⟨R0,real0⟩ := baire_exists_l (kp_pair_l (ZF.modelsKP XZ)) XZ w0
    obtain ⟨u,ur,cu,bu⟩ := rel_le_canonical_pair XZ (S:=k z) real0
      ((real0.2 cv).mpr (fn0_function_l (ZF.modelsKP XZ) cr)) ((real0.2 bv').mpr (fn0_function_l (ZF.modelsKP XZ) bx))
    obtain ⟨v,_,vv⟩ := value_name_l u
    have rp : Rp_value_d NZ ω η P R G (e u) := ⟨n,C,S,t,hn,st,k,kg,v,u,vv,keep u v vv,fn0_of_function_l (ZF.modelsKP XZ) ((real0.2 u).mp ur)⟩
    have ords := zhu_prefix_all_ordinals NZ hw fa prod hn st.stage g e base
    exact ⟨e u,rp,commute z ▸ ec ▸ (vp_rel_image_iff EZ XZ f ords).mp cu,commute z ▸ eb ▸ (vp_rel_image_iff EZ XZ f ords).mp bu⟩

#print axioms zhu_Rp_relative_join
end UltimateL.RouteCol
