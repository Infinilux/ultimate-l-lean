import ColumnZhuFixedContinuationTruth
import YesMetaZFC.Model.Forcing.Ground.RankExtension
import YesMetaZFC.Model.Forcing.Collapse.ProductRankAbsorption
import YesMetaZFC.Model.Forcing.Ground.RealGround

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M:Structure.{0}} (CM:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "ext" => YesMetaZFC.Model.Forcing.Internal.extension_l
set_option maxHeartbeats 6500000
set_option maxRecDepth 5000

/-- One original product generic on W induces the literal native
rank-window generic, whose extension embeds onto the entire rank
V_check(m) of W[H]. Both canonical R* values agree under that map.
Every checked rank-window field also agrees with its actual checked
upper value and each local name has its actual upper evaluation. -/
theorem zhu_rank_common_Rstar
    {c D T w m:M.Domain} (source:Smem_d I c D T)
    (hw:M.IsOmega w) (wm:M.mem w m)
    (reg:M.IsRegularCardinal I m) (strong:M.IsStrongLimitCardinal I m)
    (rank:V_d I m D)
    (NC:(smdl_structure_l I (R:=T) source.1.2.1).Models ZFC)
    {ω η P R W:(smdl_structure_l I (R:=T) source.1.2.1).Domain}
    (wval:ω.val=w)
    (omega:(smdl_structure_l I (R:=T) source.1.2.1).IsOmega ω)
    (heights:(smdl_structure_l I (R:=T) source.1.2.1).IsSetFunctionFromTo
      (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l NC))) η ω W)
    (pd:Fp_product_d (ZFC.models_zf_l NC) ω η P R)
    {G:M.Domain→Prop} (gen:Generic_d M P.val R.val P.val G) :
    let N:=smdl_structure_l I (R:=T) source.1.2.1
    let NZ:=ZFC.models_zf_l NC
    let E:=ext M Z P.val R.val P.val G
    let L:=ext N NZ P R P (G ∘ Subtype.val)
    let inc:FullMap N M:=⟨Subtype.val,fun _ _ h=>Subtype.ext h,smem_full_l I source (v_transitive_l I rank)⟩
    let OE:=image_cond_order_l (ZF.modelsKP NZ) Z.1 inc.map inc.inj inc.full (pd.order_l NZ)
    let EZ:=preserves_zf_l OE Z gen
    ∃ j:FullMap M E,(∀a,Gval_d M P.val R.val P.val G a (j.map a))∧
      ∃ t:FullMap L E,∃ V:E.Domain,V_d (kp_pair_l (ZF.modelsKP EZ)) (j.map m) V∧
        (∀ x,E.mem x V↔∃ a,t.map a=x)∧
        (∀ a x,Qval_d N P R P (G ∘ Subtype.val) a x→Qval_d M P.val R.val P.val G a.val (t.map x))∧
        (∀ a x,Gval_d N P R P (G ∘ Subtype.val) a x→t.map x=j.map a.val)∧
        ∃ r0 r1 v0 v1,Rp_name_d NZ ω η P r0∧Qval_d N P R P (G ∘ Subtype.val) r0 v0∧
          Rp_name_d Z ω.val η.val P.val r1∧Qval_d M P.val R.val P.val G r1 v1∧t.map v0=v1 := by
  dsimp only
  let N:=smdl_structure_l I (R:=T) source.1.2.1
  let NZ:=ZFC.models_zf_l NC
  let E:=ext M Z P.val R.val P.val G
  let L:=ext N NZ P R P (G ∘ Subtype.val)
  let inc:FullMap N M:=⟨Subtype.val,fun _ _ h=>Subtype.ext h,smem_full_l I source (v_transitive_l I rank)⟩
  have hu:M.IsOmega ω.val:=wval.symm ▸ hw
  have fa:=image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair (ZF.modelsKP Z)) inc.map inc.inj inc.full heights
  have prod:=pd.ground_image_l NZ Z inc.map inc.inj inc.full omega hu heights
  let OE:=prod.order_l Z
  let EZ:=preserves_zf_l OE Z gen
  obtain ⟨b,bg⟩:=gen.inhabited
  obtain ⟨j,jc,jf,ji⟩:=check_map_l OE Z gen bg
  let e:FullMap M E:=⟨j,ji,jf⟩
  have eg a: Gval_d M P.val R.val P.val G a (j a):=
    (gval_check_map_l OE Z gen bg j jc a (j a)).mpr rfl
  obtain ⟨V,_,vr,t,ti,tr,tf,vals,_,_⟩:=rank_extension_l CM source hw wm reg strong rank NZ
    (pd.order_l NZ) gen bg j ji jf jc
  let te:FullMap L E:=⟨t,ti,tf⟩
  have low:=gen.ground_pull_l (ZF.modelsKP NZ) Z.1 inc.map inc.inj inc.full
  have lg (a:N.Domain) (x:L.Domain) (h:Gval_d N P R P (G ∘ Subtype.val) a x):
      t x=j a.val:=by
    obtain ⟨q,τ,qg,ck,value⟩:=h
    have ch:Check_d M q.val a.val τ.val:=image_check_l inc.map inc.inj inc.full (ZF.modelsKP NZ) Z.1 ck
    exact (show Gval_d M P.val R.val P.val G a.val (t x) from
      ⟨q.val,τ.val,qg,ch,vals τ x value⟩).unique_l OE Z gen (eg a.val)
  obtain ⟨l,lbase,forward,backward⟩:=Smem_d.product_reals_l Z source (v_transitive_l I rank) rank NZ
    omega heights pd gen j eg
  have LZ:=preserves_zf_l (pd.order_l NZ) NZ low
  let k:FullMap N E:=inc.composed e
  have comm a : t (l a)=k.map a:=lg a (l a) (lbase a)
  have real0 your : Rp_value_d NZ ω η P R (G ∘ Subtype.val) your→Fn0_d (l ω) (l ω) your:=
    fun h=>h.function_l NZ omega heights pd low l lbase
  have real1 your : Rp_value_d Z ω.val η.val P.val R.val G your→Fn0_d (j ω.val) (j ω.val) your:=
    fun h=>h.function_l Z hu fa prod gen j eg
  have readEq {x:E.Domain}{y:L.Domain}(fx:Fn0_d (l ω) (l ω) y)
      (fy:Fn0_d (j ω.val) (j ω.val) x)(r:Fn_read_d k.map l y x):t y=x:=
    r.image_eq_l (ZF.modelsKP EZ) (ZF.modelsKP LZ) t ti tf k.full comm fx
      (fn0_function_l (ZF.modelsKP EZ) fy).1.1
  have realImage (x:E.Domain):
      Rp_value_d Z ω.val η.val P.val R.val G x↔
      ∃ y,Rp_value_d NZ ω η P R (G ∘ Subtype.val) y∧t y=x:=by
    constructor
    · intro hx
      obtain ⟨y,hy,r⟩:=((backward x (real1 x hx))).mp hx
      exact ⟨y,hy,readEq (real0 y hy) (real1 x hx) r⟩
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨x,hx,r⟩:=forward y hy
      exact (readEq (real0 y hy) (real1 x hx) r).symm ▸ hx
  obtain ⟨r0,rn0⟩:=rp_name_exists_l NZ omega heights pd
  obtain ⟨v0,rv0,re0⟩:=rn0.value_l NZ omega heights pd low
  obtain ⟨r1,rn1⟩:=rp_name_exists_l Z hu fa prod
  obtain ⟨v1,rv1,re1⟩:=rn1.value_l Z hu fa prod gen
  have same:t v0=v1:=by
    apply EZ.1.eq_of_same_members
    intro x
    exact (tf v0 x).trans ((exists_congr fun y=>and_congr_left fun _=>re0 y).trans
      ((realImage x).symm.trans (re1 x).symm))
  exact ⟨e,eg,te,V,vr,tr,vals,lg,r0,r1,v0,v1,rn0,rv0,rn1,rv1,same⟩

#print axioms zhu_rank_common_Rstar
end UltimateL.RouteCol
