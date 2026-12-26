import UBDerivedDensePushGlobal
import UBDerivedActualCollapse
import YesMetaZFC.Model.Forcing.TwoStep.ProductExtension
import YesMetaZFC.Model.Forcing.TwoStep.Generic.Recovery
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 6500000
include Z in
/-- Actual reverse product factorization, with the precise old
first-coordinate projection and true second generic. -/
theorem zhu_product_reverse {Q T P U C R b : M.Domain}
    (prod : Prod_d Z Q T P U C R)
    (O : Cond_order_d M Q T Q) (L : Cond_order_d M P U P)
    (OP : Cond_order_d M C R C)
    (hb : M.mem b Q) (top : ∀ q,M.mem q Q→Entry_d M q b T)
    {Jg : M.Domain→Prop} (jg : Generic_d M C R C Jg) :
    ∃ H : M.Domain→Prop,∃ hg : Generic_d M Q T Q H,
      H b∧
      ∃ j : FullMap M (extension_l M Z Q T Q H),
      (∀ a t,Check_d M b a t→Qval_d M Q T Q H t (j.map a))∧
      (∀ a,Gval_d M Q T Q H a (j.map a))∧
      ∃ K : (extension_l M Z Q T Q H).Domain→Prop,
      Generic_d (extension_l M Z Q T Q H) (j.map P) (j.map U) (j.map P) K∧
      (∀ c,Jg c↔M.mem c C∧∃ p s,KPair_d M c p s∧H p∧K (j.map s))∧
      (∀ p,H p↔∃ c s,Jg c∧KPair_d M c p s)∧
      Miso_over_d (extension_l M Z C R C Jg)
        (extension_l (extension_l M Z Q T Q H) (preserves_zf_l O Z hg) (j.map P) (j.map U) (j.map P) K)
        (Gval_d M C R C Jg) (fun a=>Gval_d (extension_l M Z Q T Q H) (j.map P) (j.map U) (j.map P) K (j.map a)) := by
  obtain ⟨A,an,aName,_⟩ := zf_check_l M Z hb P
  obtain ⟨T0,tn,tName,_⟩ := zf_check_l M Z hb U
  have bbelow : Below_d M Q T Q b b := below_refl_l O hb (fun eq=>KP.mem_irrefl_d (ZF.modelsKP Z) Q (eq ▸ hb))
  have pre := check_preord_force_l O Z hb an tn ⟨L.refl,L.trans⟩ bbelow
  obtain ⟨W,C0,R0,_,step,OS⟩ := two_step_l O Z aName tName hb pre
  obtain ⟨F,fn,read,dmap⟩ := prod.step_map_l Z O L hb top an tn step OS
  let V := Push_generic_d C0 R0 F Jg
  have vg := zhu_dense_push_global Z dmap OP OS jg
  let H := First_generic_d M Q T V
  have hg := two_step_generic_l O Z step OS tName vg
  have bh : H b := by
    obtain ⟨x,hx⟩ := vg.inhabited
    obtain ⟨p,s,px,_,hp,_⟩ := (step.conditions x).mp (vg.proper x hx).1
    exact ⟨hb,x,p,s,hx,px,hp.2.2⟩
  obtain ⟨j0,ck,jf,ji⟩ := check_map_l O Z hg bh
  let j : FullMap M (extension_l M Z Q T Q H) := ⟨j0,ji,jf⟩
  have ground a := (gval_check_map_l O Z hg bh j0 ck a (j0 a)).mpr rfl
  let E := extension_l M Z Q T Q H
  let ZE := preserves_zf_l O Z hg
  let K := Second_generic_d M Z Q T Q H V (j.map P) (j.map U)
  have av := ck P A an
  have tv := ck U T0 tn
  have kg : Generic_d E (j.map P) (j.map U) (j.map P) K := two_step_second_l O Z step OS pre vg av tv
  have pull := dmap.pull_push_l Z OP OS jg
  have rows c : Jg c↔M.mem c C∧∃ p s,KPair_d M c p s∧H p∧K (j.map s) := by
    constructor
    · intro gc
      obtain ⟨x,cx⟩ := dmap.total c (jg.proper c gc).1 (jg.proper c gc).2
      have vx : V x := ⟨(dmap.domain c x cx).2.1,c,x,gc,cx,OS.refl x (dmap.domain c x cx).2.1⟩
      obtain ⟨_,p,s,t,cps,ct,xt⟩ := (read c x).mp cx
      obtain ⟨_,q,u,y,xqu,hq,uy,ky⟩ := (two_step_recover_l O Z step OS vg av tv x).mp vx
      obtain ⟨eqp,eqt⟩ := kpair_injective_l M xt xqu
      subst q u
      have eq := qval_unique_l (ck s t ct) uy
      have ks : K (j0 s) := eq.symm ▸ ky
      exact ⟨(jg.proper c gc).1,p,s,cps,hq,ks⟩
    · rintro ⟨cc,p,s,cps,hp,ks⟩
      obtain ⟨x,cx⟩ := dmap.total c cc (fun eq=>KP.mem_irrefl_d (ZF.modelsKP Z) C (eq ▸ cc))
      obtain ⟨_,p',s',t,cp',ct,xt⟩ := (read c x).mp cx
      obtain ⟨eqp,eqs⟩ := kpair_injective_l M cp' cps
      subst p' s'
      have vx : V x := (two_step_recover_l O Z step OS vg av tv x).mpr
        ⟨(dmap.domain c x cx).2.1,p,t,j.map s,xt,hp,ck s t ct,ks⟩
      have h : Pull_generic_d M F V c := ⟨x,cx,vx⟩
      exact congrFun pull c ▸ h
  have hproj p : H p↔∃ c s,Jg c∧KPair_d M c p s := by
    constructor
    · intro hp
      obtain ⟨s,ks⟩ := kg.inhabited
      obtain ⟨s0,sp,rfl⟩ := (j.full P s).mp (kg.proper s ks).1
      obtain ⟨c,cp⟩ := I.total p s0
      exact ⟨c,s0,(rows c).mpr ⟨(prod.pair c).mpr ⟨p,(hg.proper p hp).1,s0,sp,cp⟩,p,s0,cp,hp,ks⟩,cp⟩
    · rintro ⟨c,s,gc,cp⟩
      obtain ⟨_,p',s',cp',hp,_⟩ := (rows c).mp gc
      exact (kpair_injective_l M cp' cp).1 ▸ hp
  have ord' := image_cond_order_l (ZF.modelsKP Z) ZE.1 j.map j.inj j.full L
  obtain ⟨g0,iso⟩ := prod.extension_l Z O L OP top hg bh j.map ck (fun _ _ _ _=>Iff.rfl) ord' kg
  have eq : Prod_generic_d Z C j.map K=Jg := funext fun c=>propext (rows c).symm
  exact ⟨H,hg,bh,j,ck,ground,K,kg,rows,hproj,eq ▸ iso⟩

#print axioms zhu_product_reverse
end UltimateL.RouteCol
