import UBDerivedLevyBirthCompare
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M E X:Structure.{0}} (Z:M.Models ZF)(ZE:E.Models ZF)(ZX:X.Models ZF)
set_option maxHeartbeats 6500000
include Z ZE ZX in
/-- Two actual bounded-stage models with an isomorphism over the
original checked naturals have exactly the same literal reals, even
when the later model has additional checked prefix parameters. -/
theorem zhu_prefix_birth_at (j:FullMap M E)(k:FullMap E X)(u:FullMap M X)
    (comm:∀a,k.map (j.map a)=u.map a)
    {w P R:M.Domain}{Q T:E.Domain}
    {G:M.Domain→Prop}{H:E.Domain→Prop}
    (O:Cond_order_d M P R P)(_L:Cond_order_d E Q T Q)
    (g:Generic_d M P R P G)(_h:Generic_d E Q T Q H)
    (iso:Miso_over_d (extension_l M Z P R P G) (extension_l E ZE Q T Q H)
      (Gval_d M P R P G) (fun a=>Gval_d E Q T Q H (j.map a)))
    (i:FullMap (extension_l M Z P R P G) X)
    (ig:∀a y,Gval_d M P R P G a y→i.map y=u.map a)
    (f:FullMap (extension_l E ZE Q T Q H) X)
    (fg:∀a y,Gval_d E Q T Q H a y→f.map y=k.map a)
    {x:X.Domain}(xr:Fn0_d (u.map w) (u.map w) x):
    (∃y,i.map y=x)↔∃y,f.map y=x:=by
  obtain ⟨a,onto,over⟩:=zhu_residual_iso_full iso
  let b:=a.composed f
  let ZD:=preserves_zf_l O Z g
  obtain ⟨p,pg⟩:=g.inhabited
  obtain ⟨c0,ck,cf,ci⟩:=check_map_l O Z g pg
  let c:FullMap M (extension_l M Z P R P G):=⟨c0,ci,cf⟩
  have cg t:Gval_d M P R P G t (c.map t):=(gval_check_map_l O Z g pg c0 ck t (c0 t)).mpr rfl
  have iread t:i.map (c.map t)=u.map t:=ig _ _ (cg t)
  have bread t:b.map (c.map t)=u.map t:=(fg _ _ ((over t _).mp (cg t))).trans (comm t)
  have xri:Fn0_d (i.map (c.map w)) (i.map (c.map w)) x:=iread w ▸ xr
  have xrb:Fn0_d (b.map (c.map w)) (b.map (c.map w)) x:=bread w ▸ xr
  constructor
  · rintro ⟨v,vx⟩
    exact ⟨a.map v,zhu_real_image_agreement ZD ZX c i b (fun t _=>(iread t).trans (bread t).symm) xri vx⟩
  · rintro ⟨v,vx⟩
    obtain ⟨t,tv⟩:=onto v
    have tx:b.map t=x:=(congrArg f.map tv).trans vx
    exact ⟨t,zhu_real_image_agreement ZD ZX c b i (fun t _=>(bread t).trans (iread t).symm) xrb tx⟩
#print axioms zhu_prefix_birth_at
end UltimateL.RouteCol
