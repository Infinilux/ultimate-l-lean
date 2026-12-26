import ColumnZhuPositivePrefix
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.Intro UltimateL.Intro.WeakCollapse
variable {M N:Structure.{0}}
/-- Convert a true onto membership isomorphism into its full map. -/
def vp_full_of_iso (f:M.Domain→N.Domain) (mem:∀a b,M.mem a b↔N.mem (f a) (f b))
    (inj:Function.Injective f) (onto:Function.Surjective f):FullMap M N :=
  ⟨f,inj,fun a y=>by
    obtain ⟨b,rfl⟩:=onto y
    exact (mem b a).symm.trans ⟨fun h=>⟨b,h,rfl⟩,fun ⟨v,h,eq⟩=>inj eq ▸ h⟩⟩

variable {W:Structure.{0}} (CW:W.Models ZFC)
local_alias "Z"=>ZFC.models_zf_l CW
local_alias "K"=>ZF.modelsKP Z
local_alias "J"=>kp_pair_l K
set_option maxHeartbeats 10000000
include CW in
/-- Given a genuine bounded forcing generic h and a subsequent
finite-support collapse over W[h], absorb h into the first collapse
block over W. All bounded symmetric reals coincide literally via
one full isomorphism, as do all ordinal-set ground parameters. -/
theorem vp_zhu_symmetric_absorption
    {ω η κ o n U P R Q T C S b:W.Domain}
    (hw:W.IsOmega ω) (ho:W.mem o ω) (empty:∀x,¬W.mem x o)
    (hn:W.mem n ω) (succ:W.SuccessorOf n o)
    (heights:W.IsSetFunctionFromTo J η ω U) (row:Entry_d W o κ η)
    (card:W.IsUncountableCardinal J ω κ) (size:W.CardinalLessOrEqual J Q κ)
    (O:Cond_order_d W Q T Q) (hb:W.mem b Q)
    (top:∀q,W.mem q Q→Entry_d W q b T)
    (product:Fp_product_d Z ω η P R) (joint:Prod_d Z Q T P R C S)
    (OC:Cond_order_d W C S C)
    {h:W.Domain→Prop} (gh:Generic_d W Q T Q h) (bh:h b)
    (k:FullMap W (extension_l W Z Q T Q h))
    (checks:∀a t,Check_d W b a t→Qval_d W Q T Q h t (k.map a))
    {G:(extension_l W Z Q T Q h).Domain→Prop}
    (g:Generic_d (extension_l W Z Q T Q h) (k.map P) (k.map R) (k.map P) G):
    let E:=extension_l W Z Q T Q h
    let ZE:=preserves_zf_l O Z gh
    let Y:=extension_l E ZE (k.map P) (k.map R) (k.map P) G
    ∃ G₀:W.Domain→Prop,Generic_d W P R P G₀∧
      ∃ f:FullMap (extension_l W Z P R P G₀) Y,
        Function.Surjective f.map∧
        (∀a y,Gval_d W P R P G₀ a y↔Gval_d E (k.map P) (k.map R) (k.map P) G (k.map a) (f.map y))∧
        (∀y,Rp_value_d Z ω η P R G₀ y↔
          Rp_value_d ZE (k.map ω) (k.map η) (k.map P) (k.map R) G (f.map y)) := by
  intro E ZE Y
  let F:=Prod_generic_d Z C k.map G
  have omega:E.IsOmega (k.map ω):=image_omega_kp_l k.map k.inj k.full Z (ZF.modelsKP ZE) hw
  have fa:=image_function_l (hEN:=ZE.1) (hPN:=KP.exists_pair (ZF.modelsKP ZE)) k.map k.inj k.full heights
  have prod':Fp_product_d ZE (k.map ω) (k.map η) (k.map P) (k.map R):=
    product.ground_image_l Z ZE k.map k.inj k.full hw omega heights
  have hn':E.mem (k.map n) (k.map ω):=k.mem.mpr hn
  have nn:n≠o:=fun eq=> (empty o (eq ▸ succ.predecessor_mem)).elim
  have empty':∀ x:E.Domain,¬E.mem x (k.map o):=fun x hx=>by
    obtain ⟨a,ao,_⟩:=(k.full o x).mp hx
    exact empty a ao
  have nn':k.map n≠k.map o:=fun eq=>nn (k.inj eq)
  obtain ⟨genF,f₂,m₂,i₂,o₂,gr₂,stage₂⟩:=
    joint.step_prefix_l Z hw heights O top product OC gh bh k.map k.inj k.full checks g
  obtain ⟨G₀,g₀,f₁,m₁,i₁,o₁,gr₁,stage₁⟩:=
    fp_first_coherent_l CW hw ho empty hn succ heights row card size O hb top product joint OC genF
  let X:=extension_l W Z P R P G₀
  let Z0:=preserves_zf_l (product.order_l Z) Z g₀
  let ZX:=preserves_zf_l OC Z genF
  let ZY:=preserves_zf_l (prod'.order_l ZE) ZE g
  let f:FullMap X Y:=vp_full_of_iso (f₂ ∘ f₁) (fun a b=>(m₁ a b).trans (m₂ (f₁ a) (f₁ b)))
    (i₂.comp i₁) (o₂.comp o₁)
  have fo:Function.Surjective f.map:=o₂.comp o₁
  have fg a y:= (gr₁ a y).trans (gr₂ a (f₁ y))
  refine ⟨G₀,g₀,f,fo,fg,fun y=>?_⟩
  have move (m C₀ S₀ t:W.Domain) (mw:W.mem m ω) (mn:m≠o)
      (stage:Fp_stage_d Z ω η m C₀ S₀ t):
      let H₀:=fun p=>W.mem p C₀∧G₀ p
      let H₁:=fun p=>E.mem p (k.map C₀)∧G p
      let X₀:=extension_l W Z C₀ S₀ C₀ H₀
      let Y₀:=extension_l E ZE (k.map C₀) (k.map S₀) (k.map C₀) H₁
      ∃ u:FullMap X₀ Y₀,Function.Surjective u.map∧
        (∀a z,Gval_d W C₀ S₀ C₀ H₀ a z↔
          Gval_d E (k.map C₀) (k.map S₀) (k.map C₀) H₁ (k.map a) (u.map z))∧
        ∀ z v,(∃τ,Qval_d W C₀ S₀ C₀ H₀ τ z∧Qval_d W P R P G₀ τ v)↔
          ∃σ,Qval_d E (k.map C₀) (k.map S₀) (k.map C₀) H₁ σ (u.map z)∧
            Qval_d E (k.map P) (k.map R) (k.map P) G σ (f.map v) := by
    obtain ⟨D,V,short,OD,h₀,hj,e₁,me₁,ie₁,oe₁,ge₁,ce₁⟩:=stage₁ m C₀ S₀ t mw mn stage
    obtain ⟨e₂,me₂,ie₂,oe₂,ge₂,ce₂⟩:=stage₂ m C₀ S₀ D V mw stage.stage short OD
    let u:=vp_full_of_iso (e₂ ∘ e₁) (fun a b=>(me₁ a b).trans (me₂ (e₁ a) (e₁ b))) (ie₂.comp ie₁) (oe₂.comp oe₁)
    exact ⟨u,oe₂.comp oe₁,fun a z=>(ge₁ a z).trans (ge₂ a (e₁ z)),
      fun z v=>(ce₁ z v).trans (ce₂ (e₁ z) (f₁ v))⟩
  constructor
  · intro old
    obtain ⟨m,C₀,S₀,t,mw,mn,stage,j,ground,τ,z,tz,ty,fn⟩:=
      vp_rp_positive_prefix Z hw empty hn nn heights product g₀ old
    obtain ⟨u,_,gr,co⟩:=move m C₀ S₀ t mw mn stage
    have stage':Fp_stage_d ZE (k.map ω) (k.map η) (k.map m) (k.map C₀) (k.map S₀) (k.map t):=
      stage.ground_image_l Z ZE k.map k.inj k.full hw omega heights mw
    let H₀:=fun p=>W.mem p C₀∧G₀ p
    let H₁:=fun p=>E.mem p (k.map C₀)∧G p
    have gC:Generic_d W C₀ S₀ C₀ H₀:=(stage.stage.extension_l Z product hw mw heights g₀).1
    have gD:Generic_d E (k.map C₀) (k.map S₀) (k.map C₀) H₁:=
      (stage'.stage.extension_l ZE prod' omega (k.mem.mpr mw) fa g).1
    let ZC:=preserves_zf_l (stage.stage.order_l Z) Z gC
    let ZD:=preserves_zf_l (stage'.stage.order_l ZE) ZE gD
    obtain ⟨a,ah⟩:=gD.inhabited
    obtain ⟨l,lc,lf,li⟩:=check_map_l (stage'.stage.order_l ZE) ZE gD ah
    have base a:=
      (gval_check_map_l (stage'.stage.order_l ZE) ZE gD ah l lc a (l a)).mpr rfl
    have eqω:u.map (j ω)=l (k.map ω):=((gr ω (j ω)).mp (ground ω)).unique_l
      (stage'.stage.order_l ZE) ZE gD (base (k.map ω))
    have f':Fn0_d (l (k.map ω)) (l (k.map ω)) (u.map z):=eqω ▸
      (rq_fn_image_l ZC ZD u.map u.inj u.full _ _ _).mp fn
    obtain ⟨σ,sz,sy⟩:=(co z y).mp ⟨τ,tz,ty⟩
    exact ⟨k.map m,k.map C₀,k.map S₀,k.map t,k.mem.mpr mw,stage',l,base,σ,u.map z,sz,sy,f'⟩
  · intro new
    obtain ⟨m',C',S',t',mw',mn',stage',l,base,σ,z',sz',sy,fn'⟩:=
      vp_rp_positive_prefix ZE omega empty' hn' nn' fa prod' g new
    obtain ⟨m,mw,rfl⟩:=(k.full ω m').mp mw'
    have mn:m≠o:=fun eq=>mn' (congrArg k.map eq)
    obtain ⟨C₀,S₀,t,stage⟩:=product.stage_l Z hw mw heights
    have stage'' :=stage.ground_image_l Z ZE k.map k.inj k.full hw omega heights mw
    obtain ⟨rfl,rfl,rfl⟩:=stage'.unique_l ZE stage''
    obtain ⟨u,onto,gr,co⟩:=move m C₀ S₀ t mw mn stage
    obtain ⟨z,rfl⟩:=onto z'
    let H₀:=fun p=>W.mem p C₀∧G₀ p
    let H₁:=fun p=>E.mem p (k.map C₀)∧G p
    have gC:Generic_d W C₀ S₀ C₀ H₀:=(stage.stage.extension_l Z product hw mw heights g₀).1
    have gD:Generic_d E (k.map C₀) (k.map S₀) (k.map C₀) H₁:=
      (stage''.stage.extension_l ZE prod' omega (k.mem.mpr mw) fa g).1
    let ZC:=preserves_zf_l (stage.stage.order_l Z) Z gC
    let ZD:=preserves_zf_l (stage''.stage.order_l ZE) ZE gD
    obtain ⟨a,ah⟩:=gC.inhabited
    obtain ⟨j,jc,jf,ji⟩:=check_map_l (stage.stage.order_l Z) Z gC ah
    have ground a:=(gval_check_map_l (stage.stage.order_l Z) Z gC ah j jc a (j a)).mpr rfl
    have eqω:u.map (j ω)=l (k.map ω):=((gr ω (j ω)).mp (ground ω)).unique_l
      (stage''.stage.order_l ZE) ZE gD (base (k.map ω))
    have fn:Fn0_d (j ω) (j ω) z:=(rq_fn_image_l ZC ZD u.map u.inj u.full _ _ _).mpr (eqω.symm ▸ fn')
    obtain ⟨τ,tz,ty⟩:=(co z y).mpr ⟨σ,sz',sy⟩
    exact ⟨m,C₀,S₀,t,mw,stage,j,ground,τ,z,tz,ty,fn⟩

#print axioms vp_zhu_symmetric_absorption
end UltimateL.RouteCol

