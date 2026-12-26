import ColumnZhuCrossRealEquality
import ColumnZhuStableContinuationTruth

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary Descriptive
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.HODSeat.RelativeDegree.Vopenka
variable {N O : Structure.{0}} (NZ:N.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP NZ)
local_alias "ext" => YesMetaZFC.Model.Forcing.Internal.extension_l
set_option maxHeartbeats 6000000
set_option maxRecDepth 5000

/-- The continuation formula of the actual captured bad generic is
exactly the fixed inner truth in the actual original common collapse.
The specified full isomorphism preserves both symmetric R* and all
checked ground objects; the queried literal real is aligned by both
background maps, not assumed to be a check of an original ground real. -/
theorem zhu_fixed_continuation_truth
    {ω η P R W Q T o a deck r:N.Domain} (hw:N.IsOmega ω)
    (empty:∀ x,¬N.mem x o)
    (heights:N.IsSetFunctionFromTo I η ω W)
    (product:Fp_product_d NZ ω η P R)
    (Od:Cond_order_d N Q T Q)
    {G Gbad:N.Domain→Prop}
    (g:Generic_d N P R P G) (bad:Generic_d N Q T Q Gbad)
    (j0:FullMap N (ext N NZ P R P G)) (j0g:∀ v,Gval_d N P R P G v (j0.map v))
    (j:FullMap N (ext N NZ Q T Q Gbad)) (_jg:∀ v,Gval_d N Q T Q Gbad v (j.map v))
    {K:(ext N NZ Q T Q Gbad).Domain→Prop}
    (kg:Generic_d (ext N NZ Q T Q Gbad) (j.map P) (j.map R) (j.map P) K)
    (f:FullMap (ext N NZ P R P G)
      (ext (ext N NZ Q T Q Gbad) (preserves_zf_l Od NZ bad) (j.map P) (j.map R) (j.map P) K))
    (fo:Function.Surjective f.map)
    (fg:∀ v x,Gval_d N P R P G v x→Gval_d (ext N NZ Q T Q Gbad) (j.map P) (j.map R) (j.map P) K (j.map v) (f.map x))
    (rp:Rp_name_d NZ ω η P r)
    {Rstar:(ext N NZ P R P G).Domain} (rv:Qval_d N P R P G r Rstar)
    (read:∀x,Rp_value_d NZ ω η P R G x↔Rp_value_d (preserves_zf_l Od NZ bad) (j.map ω) (j.map η) (j.map P) (j.map R) K (f.map x))
    (pack:KPair_d N a η deck)
    (s:FullMap (ext N NZ P R P G) O) (t:FullMap (ext N NZ Q T Q Gbad) O)
    (nat:∀ n,N.mem n ω→s.map (j0.map n)=t.map (j.map n))
    {x:(ext N NZ P R P G).Domain} {y:(ext N NZ Q T Q Gbad).Domain}
    (xr:Fn0_d (j0.map ω) (j0.map ω) x) (yr:Fn0_d (j.map ω) (j.map ω) y)
    (xy:s.map x=t.map y) :
    ZhuStableContinuationQuery (preserves_zf_l Od NZ bad) (j.map ω) (j.map a) y↔
      Formula.satisfies (⟨fun i=>[Rstar,j0.map deck,x].get i,fun _=>Rstar⟩:Env (ext N NZ P R P G) 3) zhuStableInnerFormula:=by
  let X:=ext N NZ P R P G
  let E:=ext N NZ Q T Q Gbad
  let XZ:=preserves_zf_l (product.order_l NZ) NZ g
  let EZ:=preserves_zf_l Od NZ bad
  let Y:=ext E EZ (j.map P) (j.map R) (j.map P) K
  have hw' := image_omega_kp_l j.map j.inj j.full NZ (ZF.modelsKP EZ) hw
  have heights' := image_function_l (hEN:=EZ.1) (hPN:=KP.exists_pair (ZF.modelsKP EZ)) j.map j.inj j.full heights
  have product' := product.ground_image_l NZ EZ j.map j.inj j.full hw hw' heights
  let YZ:=preserves_zf_l (product'.order_l EZ) EZ kg
  have empty':∀ x:E.Domain,¬E.mem x (j.map o):=fun x hx=>by
    obtain ⟨v,v0,_⟩:=(j.full o x).mp hx
    exact empty v v0
  obtain ⟨p,hp⟩:=kg.inhabited
  obtain ⟨k,kc,kf,ki⟩:=check_map_l (product'.order_l EZ) EZ kg hp
  let e:FullMap E Y:=⟨k,ki,kf⟩
  have eg v := (gval_check_map_l (product'.order_l EZ) EZ kg hp k kc v (k v)).mpr rfl
  have comm v : f.map (j0.map v)=e.map (j.map v) :=
    (fg v (j0.map v) (j0g v)).unique_l (product'.order_l EZ) EZ kg (eg (j.map v))
  have coords u v (hu:X.mem u (j0.map ω)) (hv:E.mem v (j.map ω)) (uv:s.map u=t.map v):
      f.map u=e.map v := by
    obtain ⟨n,nn,rfl⟩:=(j0.full ω u).mp hu
    obtain ⟨m,_,rfl⟩:=(j.full ω v).mp hv
    have eq:n=m := j.inj (t.inj ((nat n nn).symm.trans uv))
    subst m
    exact comm n
  have sameX:=zhu_cross_real_equality XZ EZ YZ s t f e xr yr xy coords
  obtain ⟨r',rp'⟩:=rp_name_exists_l EZ hw' heights' product'
  obtain ⟨Rstar',rv',read'⟩:=rp'.value_l EZ hw' heights' product' kg
  obtain ⟨R0,rv0,read0⟩:=rp.value_l NZ hw heights product g
  have rr:R0=Rstar:=qval_unique_l rv0 rv
  subst R0
  have sameR:f.map Rstar=Rstar':=by
    apply YZ.1.eq_of_same_members
    intro u
    obtain ⟨v,rfl⟩:=fo u
    exact f.mem.trans ((read0 v).trans ((read v).trans (read' (f.map v)).symm))
  have q:=zhu_stable_continuation_truth EZ (u:=y) hw' empty' heights' product' rp' kg e eg rv'
    (image_kpair_l j.map j.full pack)
  let ρ:Env X 3:=⟨fun i=>[Rstar,j0.map deck,x].get i,fun _=>Rstar⟩
  have iso:=vp_surj_full_truth f fo zhuStableInnerFormula ρ
  have row:(image_env_l f.map ρ).bound=
      (fun i:Fin 3=>[Rstar',e.map (j.map deck),e.map y].get i):=by
    funext i
    exact Fin.cases sameR (Fin.cases (comm deck) (Fin.cases sameX (fun i=>i.elim0))) i
  exact q.trans ((iso.trans (Formula.closed_env_l _ zhuStableInnerFormula_closed row)).symm)

#print axioms zhu_fixed_continuation_truth
end UltimateL.RouteCol
