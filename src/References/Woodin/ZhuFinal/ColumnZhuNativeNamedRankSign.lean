import ColumnZhuPrefixNamedSigns
import ColumnZhuRankCommonRstar

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M:Structure.{0}} (CM:M.Models ZFC)
local_alias "Z"=>ZFC.models_zf_l CM
local_alias "I"=>kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 6500000

/-- Interpret one accepted native signed name in the exact rank
extension of its actual upper window. The rank map is full onto the
literal V_check(m) of the whole extension and carries the named real
to the original actual real. This is not a forcing reflection
principle for arbitrary high formulas. -/
theorem zhu_native_named_rank_sign
    {φ:Formula 1 4} (hc:φ.FreeClosed)
    {w m Vm c R:M.Domain} (src:Smem_d I c Vm R)
    (hw:M.IsOmega w) (wm:M.mem w m)
    (reg:M.IsRegularCardinal I m) (strong:M.IsStrongLimitCardinal I m)
    (rank:V_d I m Vm)
    (NZ:(smdl_structure_l I (R:=R) src.1.2.1).Models ZF)
    {p q σ ω a τ b t:(smdl_structure_l I (R:=R) src.1.2.1).Domain}
    (O:Cond_order_d M p.val q.val p.val)
    (empty:∀v,¬(smdl_structure_l I (R:=R) src.1.2.1).mem v σ)
    {G:M.Domain→Prop} (gen:Generic_d M p.val q.val p.val G)
    (j:FullMap M (extension_l M Z p.val q.val p.val G))
    (jg:∀c,Gval_d M p.val q.val p.val G c (j.map c))
    {x:(extension_l M Z p.val q.val p.val G).Domain}
    (xr:Fn0_d (j.map ω.val) (j.map ω.val) x)
    (bg:G b.val) (tg:G t.val)
    (force:Qs_force_d φ p q σ ω a τ b t)
    (named:Fn_value_d NZ (j.map ∘ Subtype.val) p q p ω τ (G ∘ Subtype.val) x):
    let N:=smdl_structure_l I (R:=R) src.1.2.1
    let E:=extension_l M Z p.val q.val p.val G
    let L:=extension_l N NZ p q p (G ∘ Subtype.val)
    let EZ:=preserves_zf_l O Z gen
    ∃ f:FullMap L E,∃ V:E.Domain,V_d (kp_pair_l (ZF.modelsKP EZ)) (j.map m) V ∧
      (∀v,E.mem v V↔∃ u,f.map u=v) ∧
      (∀a x,Gval_d N p q p (G ∘ Subtype.val) a x→f.map x=j.map a.val) ∧
      ∃ k:N.Domain→L.Domain,∃ y z:L.Domain,
        (∀v,Gval_d N p q p (G ∘ Subtype.val) v (k v))∧
        f.map y=x∧Formula.satisfies (⟨fun i=>[z,k ω,k a,y].get i,fun _=>z⟩:Env L 4) φ :=by
  dsimp only
  let N:=smdl_structure_l I (R:=R) src.1.2.1
  let E:=extension_l M Z p.val q.val p.val G
  let L:=extension_l N NZ p q p (G ∘ Subtype.val)
  let EZ:=preserves_zf_l O Z gen
  let inc:FullMap N M:=⟨Subtype.val,fun _ _ h=>Subtype.ext h,smem_full_l I src (v_transitive_l I rank)⟩
  have ON:Cond_order_d N p q p:=image_cond_order_reflect_l (ZF.modelsKP NZ) Z.1 inc.map inc.inj inc.full O
  have g:=gen.ground_pull_l (ZF.modelsKP NZ) Z.1 inc.map inc.inj inc.full
  let LZ:=preserves_zf_l ON NZ g
  obtain ⟨k0,kc,kf,ki⟩:=check_map_l O Z gen bg
  have keq:k0=j.map:=funext fun c=>(gval_check_map_l O Z gen bg k0 kc c (j.map c)).mp (jg c)
  obtain ⟨V,_,vr,f,fi,fr,ff,vals,_,_⟩:=rank_extension_l CM src hw wm reg strong rank NZ
    ON gen bg k0 ki kf kc
  let e:FullMap L E:=⟨f,fi,ff⟩
  have ground (a:N.Domain) (y:L.Domain) (h:Gval_d N p q p (G ∘ Subtype.val) a y):
      e.map y=j.map a.val:=by
    obtain ⟨q',τ',qg,ck,value⟩:=h
    have ch:Check_d M q'.val a.val τ'.val:=image_check_l inc.map inc.inj inc.full (ZF.modelsKP NZ) Z.1 ck
    exact (show Gval_d M p.val q.val p.val G a.val (e.map y) from
      ⟨q'.val,τ'.val,qg,ch,vals τ' y value⟩).unique_l O Z gen (jg a.val)
  obtain ⟨k,y,yv,kg,yf,read⟩:=named
  have eq:e.map y=x:=read.image_eq_l (ZF.modelsKP EZ) (ZF.modelsKP LZ) e.map e.inj e.full
    (inc.composed j).full (fun a=>ground a (k a) (kg a)) yf (fn0_function_l (ZF.modelsKP EZ) xr).1.1
  have sn:=name_empty_l N (KP.exists_pair (ZF.modelsKP NZ)) p σ empty
  obtain ⟨z,zv⟩:=name_value_l (R:=q) (z:=p) (U:=G ∘ Subtype.val) sn
  have truth:Formula.satisfies (⟨fun i=>[z,k ω,k a,y].get i,fun _=>z⟩:Env L 4) φ:=
    (qs_truth_l NZ ON g hc bg k kg zv yv).mp ⟨t,tg,force⟩
  exact ⟨e,V,keq ▸ vr,fr,ground,k,y,z,kg,eq,truth⟩

#print axioms zhu_native_named_rank_sign
end UltimateL.RouteCol
