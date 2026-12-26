import ColumnZhuInitialFreshHigh
import ColumnZhuBGNativeGeneric
import YesMetaZFC.Model.Forcing.Collapse.FirstBlockCoherence

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary Descriptive
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 7500000

section
variable {D D' Q R G Y : M.Domain}
variable (B : ZhuBGValues CM D Q R G) (B' : ZhuBGValues CM D' Q R G)
local_alias "H" => smdl_structure_l I (R:=B'.base.T) B'.base.source.1.2.1
local_alias "ZH" => ZFC.models_zf_l B'.base.native
local_alias "J" => kp_pair_l (ZF.modelsKP ZH)
local_alias "q" => (⟨Q,B'.base.qD⟩ : H.Domain)
local_alias "r" => (⟨R,B'.base.rD⟩ : H.Domain)
local_alias "g" => (fun p : H.Domain=>M.mem p.val G)
local_alias "F" => extension_l H ZH q r q g

include B in
/-- An actual bad-filter first-block absorption, with the exact
old native dense map, its accepted condition, and the real product
generic retained. The pullback filter is born in the same low
receiver, because its graph can be cleaned to the bounded product. -/
theorem zhu_bad_initial_prefix
    (dd : M.MemberSubset D D')
    (cover : ∀p,M.mem p D→∀t,M.mem t D'→M.MemberSubset t p→M.mem t D)
    (yt : M.TransitiveSet Y) (yn : Nonempty {x // M.mem x Y})
    (CY : (rt_model_l Y yn).Models ZFC) (dy : M.MemberSubset D Y) (gy : M.mem G Y)
    {w κ η o n A T b : H.Domain}
    (hw : H.IsOmega w) (card : H.IsUncountableCardinal J w κ)
    (small : H.CardinalLessOrEqual J q κ)
    (ow : H.mem o w) (empty : ∀x,¬H.mem x o)
    (nw : H.mem n w) (succ : H.SuccessorOf n o)
    (heights : H.IsSetFunction J η) (row : Entry_d H o κ η)
    (bq : H.mem b q) (bg : M.mem b.val G) (top : ∀p,H.mem p q→Entry_d H p b r)
    (stage : Fp_prefix_d ZH w η n A T)
    (aD : M.mem A.val D) (_tD : M.mem T.val D)
    {K : M.Domain} (ky : M.mem K Y) (genK : Gset_d A.val T.val A.val B'.base.Y K) :
    ∃ C U,∃ _pair : Prod_d ZH q r A T C U, ∃ _O : Cond_order_d H C U C,
      ∃ Jg:H.Domain→Prop,Generic_d H C U C Jg∧
      (∀ c,Jg c↔∃p s,KPair_d H c p s∧M.mem p.val G∧M.mem s.val K)∧
      ∃ a Γ, Jg a∧Dmap_at_d A T A C U C Γ a∧
      ∃ Hinit,M.mem Hinit Y∧Gset_d A.val T.val A.val D' Hinit∧
        (∀ p, M.mem p.val Hinit↔Pull_generic_d H Γ Jg p) := by
  let h : H.Domain→M.Domain := Subtype.val
  have hi : Function.Injective h := fun _ _ eq=>Subtype.ext eq
  have hf := smem_full_l I B'.base.source B'.base.transitive
  let OL := stage.order_l ZH
  have gen := ((B'.base.source.generic_code_l I Z.1 B'.base.transitive (ZF.modelsKP ZH) q r q G).mp B'.base.gset).2
  obtain ⟨j,jc,jf,ji⟩ := check_map_l B'.base.order ZH gen bg
  have ground a := (gval_check_map_l B'.base.order ZH gen bg j jc a (j a)).mpr rfl
  have pins a := B'.base.checks a (j a) (ground a)
  have oa : Cond_order_d M A.val T.val A.val := image_cond_order_l (ZF.modelsKP ZH) Z.1 h hi hf OL
  have gK := zhu_bg_native_generic CM B'.base (pins A) (pins T) oa genK
  obtain ⟨C,U,pair,O⟩ := product_order_l ZH B'.base.order OL
  let Jg := Prod_generic_d ZH C j (fun p=>M.mem (B'.base.e p) K)
  obtain ⟨jg,_⟩ := pair.extension_l ZH B'.base.order OL O top gen bg j jc
    (fun _ _ _ _=>Iff.rfl) (image_cond_order_l (ZF.modelsKP ZH) (preserves_zf_l B'.base.order ZH gen).1 j ji jf OL) gK
  have read c : Jg c↔∃p s,KPair_d H c p s∧M.mem p.val G∧M.mem s.val K := by
    constructor
    · rintro ⟨_,p,s,ps,pg,sg⟩
      exact ⟨p,s,ps,pg,pins s ▸ sg⟩
    · rintro ⟨p,s,ps,pg,sk⟩
      exact ⟨(pair.pair c).mpr ⟨p,(gen.proper p pg).1,s,(image_member_l h hi hf).mp ((genK.proper _ sk).1),ps⟩,
        p,s,ps,pg,(show M.mem (B'.base.e (j s)) K from (pins s).symm ▸ sk)⟩
  obtain ⟨a,Γ,ag,map⟩ := first_prefix_absorb_l B'.base.native hw card small ow empty nw succ heights row
    B'.base.order top bq stage pair O jg
  have pullG := reg_generic_l OL O ZH map.toReg_map_d jg (map.toReg_map_d.dense_hit_l ZH O jg ag map.dense)
  -- Clean only the actual used graph rows; any irrelevant members of Γ
  -- are neither assumed bounded nor imported into the low model.
  let L := smdl_structure_l I (R:=B.base.T) B.base.source.1.2.1
  let ZL := ZFC.models_zf_l B.base.native
  let JL := kp_pair_l (ZF.modelsKP ZL)
  let l : L.Domain→M.Domain := Subtype.val
  have li : Function.Injective l := fun _ _ eq=>Subtype.ext eq
  have lf := smem_full_l I B.base.source B.base.transitive
  let aL : L.Domain := ⟨A.val,aD⟩
  let qL : L.Domain := ⟨Q,B.base.qD⟩
  obtain ⟨C0,cp⟩ := ZF.exists_cartesianProduct ZL JL qL aL
  have cp' := image_product_l (hEN:=Z.1) (hPN:=KP.exists_pair (ZF.modelsKP Z)) l li lf cp
  have cp'' := image_product_l (hEN:=Z.1) (hPN:=KP.exists_pair (ZF.modelsKP Z)) h hi hf pair.pair
  have Ceq := Z.1.eq_of_same_members C0.val C.val (fun u=>(cp' u).trans (cp'' u).symm)
  let cL : L.Domain := ⟨C.val,Ceq ▸ C0.property⟩
  obtain ⟨P,pp⟩ := ZF.exists_cartesianProduct ZL JL aL cL
  let pH : H.Domain := ⟨P.val,dd _ P.property⟩
  have p0 := image_product_l (hEN:=Z.1) (hPN:=KP.exists_pair (ZF.modelsKP Z)) l li lf pp
  have Zhigh : H.Models ZF := ZH
  obtainₛ Γ0,gr := ⟪u∈pH | u∈Γ⟫ using J
  have sub0 : M.MemberSubset Γ0.val P.val := by
    intro u um
    let uH : H.Domain := ⟨u,B'.base.transitive _ Γ0.property _ um⟩
    exact (image_member_l h hi hf).mpr (((gr uH).mp ((image_member_l h hi hf).mp um)).1)
  have ΓD := cover P.val P.property Γ0.val Γ0.property sub0
  have exactRows p s : Entry_d H p s Γ↔Entry_d H p s Γ0 := by
    constructor
    · rintro ⟨u,up,ug⟩
      have dom := map.domain p s ⟨u,up,ug⟩
      have uP := (p0 u.val).mpr ⟨p.val,(image_member_l h hi hf).mpr dom.1,
        s.val,(image_member_l h hi hf).mpr dom.2.2.1,image_kpair_l h hf up⟩
      exact ⟨u,up,(gr u).mpr ⟨(image_member_l h hi hf).mp uP,ug⟩⟩
    · rintro ⟨u,up,ug⟩
      exact ⟨u,up,((gr u).mp ug).2⟩
  let N := rt_model_l Y yn
  let NZ := ZFC.models_zf_l CY
  let IY := kp_pair_l (ZF.modelsKP NZ)
  let aY : N.Domain := ⟨A.val,dy _ aD⟩
  let cY : N.Domain := ⟨C.val,dy _ cL.property⟩
  let qY : N.Domain := ⟨Q,dy _ B.base.qD⟩
  let gY : N.Domain := ⟨G,gy⟩
  let kY : N.Domain := ⟨K,ky⟩
  let γY : N.Domain := ⟨Γ0.val,dy _ ΓD⟩
  let iY : N.Domain→M.Domain := Subtype.val
  have yi : Function.Injective iY := fun _ _ eq=>Subtype.ext eq
  have yf : ∀a z,M.mem z (iY a)↔∃b,N.mem b a∧iY b=z :=
    fun a z=>⟨fun hz=>⟨⟨z,yt _ a.property _ hz⟩,hz,rfl⟩,by rintro ⟨b,h,rfl⟩;exact h⟩
  have entH := image_entry_iff_l h hi hf (KP.exists_pair (ZF.modelsKP ZH)) Z.1
  have entY := image_entry_iff_l iY yi yf (KP.exists_pair (ZF.modelsKP NZ)) Z.1
  obtainₛ H0,hr := ⟪p∈aY | ∃ s∈cY,rd_entry0_sat_l(p,s,γY)∧∃u∈gY,∃v∈kY,kpair0_sat_l(s,u,v)⟫ using IY
  have hread p : M.mem p.val H0.val↔Pull_generic_d H Γ Jg p := by
    constructor
    · intro hp
      let p' : N.Domain := ⟨p.val,yt _ H0.property _ hp⟩
      obtain ⟨_,s,sc,ps,u,ug,v,vk,sk⟩ := (hr p').mp hp
      let s' : H.Domain := ⟨s.val,B'.base.transitive _ C.property _ sc⟩
      have ugq := (B'.base.gset.proper _ ug).1
      have vka := (genK.proper _ vk).1
      let u' : H.Domain := ⟨u.val,B'.base.transitive _ B'.base.qD _ ugq⟩
      let v' : H.Domain := ⟨v.val,B'.base.transitive _ A.property _ vka⟩
      have sk' : KPair_d H s' u' v' := (image_kpair_iff_l (ZF.modelsKP ZH) Z.1 h hi hf).mpr
        (image_kpair_l iY yf sk)
      exact ⟨s',(exactRows p s').mpr ((entH p s' Γ0).mpr ((entY p' s γY).mp ps)),
        (read s').mpr ⟨u',v',sk',ug,vk⟩⟩
    · rintro ⟨s,ps,sg⟩
      obtain ⟨u,v,sv,ug,vk⟩ := (read s).mp sg
      have dom := map.domain p s ps
      have pa := (image_member_l h hi hf).mpr dom.1
      have sc := (image_member_l h hi hf).mpr dom.2.2.1
      let p' : N.Domain := ⟨p.val,yt _ aY.property _ pa⟩
      let s' : N.Domain := ⟨s.val,yt _ cY.property _ sc⟩
      let u' : N.Domain := ⟨u.val,yt _ gy _ ug⟩
      let v' : N.Domain := ⟨v.val,yt _ ky _ vk⟩
      have ps' := (entY p' s' γY).mpr ((entH p s Γ0).mp ((exactRows p s).mp ps))
      have sv' : KPair_d N s' u' v' := (image_kpair_iff_l (ZF.modelsKP NZ) Z.1 iY yi yf).mpr (image_kpair_l h hf sv)
      exact (hr p').mpr ⟨pa,s',sc,ps',u',ug,v',vk,sv'⟩
  have subH : M.MemberSubset H0.val A.val := fun p hp=>
    let p' : N.Domain := ⟨p,yt _ H0.property _ hp⟩
    ((hr p').mp hp).1
  have actual := (B'.base.source.generic_code_l I Z.1 B'.base.transitive (ZF.modelsKP ZH) A T A H0.val).mpr
    ⟨subH,(funext fun p=>propext (hread p)).symm ▸ pullG⟩
  exact ⟨C,U,pair,O,Jg,jg,read,a,Γ,ag,map,H0.val,H0.property,actual,hread⟩
end

#print axioms zhu_bad_initial_prefix
end UltimateL.RouteCol
