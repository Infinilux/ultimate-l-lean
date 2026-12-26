import UBDerivedLevySliceIso
import ColumnZhuFullRealEquality
import YesMetaZFC.Model.Forcing.Ground.OrderCongruence
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M X:Structure.{0}} (Z:M.Models ZF) (ZX:X.Models ZF)
set_option maxHeartbeats 8500000

/-- Bounded-stage image using actual quotient and checked source map.
No prescribed embedding is needed: on real graphs it is unique. -/
def ZhuSliceBirth (j:FullMap M X) (w lam K D:M.Domain) (G:M.Domain→Prop) (x:X.Domain) : Prop :=
  Fn0_d (j.map w) (j.map w) x ∧
  ∃ β B Q T, M.mem β lam ∧ (∀ξ,M.mem ξ B↔M.mem ξ D∧M.mem ξ β) ∧
    ZhuLevySlice Z w lam K B Q T ∧
    ∃ _g:Generic_d M Q T Q (fun p=>M.mem p Q∧G p),
    ∃ i:FullMap (extension_l M Z Q T Q (fun p=>M.mem p Q∧G p)) X,
      (∀a y,Gval_d M Q T Q (fun p=>M.mem p Q∧G p) a y→i.map y=j.map a) ∧
      ∃y,i.map y=x

theorem zhu_residual_iso_full {E F:Structure.{0}} {A:Type} {P:A→E.Domain→Prop}{Q:A→F.Domain→Prop}
    (iso:Miso_over_d E F P Q):
    ∃ f:FullMap E F,Function.Surjective f.map∧∀a y,P a y↔Q a (f.map y):=by
  obtain ⟨f,mem,inj,onto,over⟩:=iso
  let g:FullMap E F:=⟨f,inj,fun a y=>by
    obtain ⟨b,rfl⟩:=onto y
    exact (mem b a).symm.trans ⟨fun h=>⟨b,h,rfl⟩,fun ⟨c,h,eq⟩=>inj eq ▸ h⟩⟩
  exact ⟨g,onto,over⟩

theorem zhu_fn0_full_read {E F:Structure.{0}} (ZE:E.Models ZF)(ZF':F.Models ZF)
    (e:FullMap E F) {a b f:E.Domain}:
    Fn0_d a b f↔Fn0_d (e.map a) (e.map b) (e.map f):=by
  let ρ : Env E 3 := ⟨fun i => [a,b,f].get i,fun _ => f⟩
  exact (fn0_sat_l ZE.1 ρ (.bound 0) (.bound 1) (.bound 2)).symm.trans
    ((delta0_image_l e.map e.inj e.full (fn0_delta_l ..) ρ).trans (fn0_sat_l ZF'.1 _ _ _ _))

include Z in
theorem zhu_slice_sub_conditions {w lam K D0 D1 P0 R0 P1 R1:M.Domain}
    (s0:ZhuLevySlice Z w lam K D0 P0 R0)(s1:ZhuLevySlice Z w lam K D1 P1 R1)
    (sub:M.MemberSubset D0 D1):M.MemberSubset P0 P1:=by
  intro p hp
  obtain ⟨fn,lv⟩:=(s0.conditions p).mp hp
  exact (s1.conditions p).mpr ⟨fn,fun x y xy=>by obtain ⟨ξ,d,n,nw,pr,yξ⟩:=lv x y xy;exact ⟨ξ,sub _ d,n,nw,pr,yξ⟩⟩

include Z in
theorem zhu_slice_equal_conditions {w lam K D0 D1 P0 R0 P1 R1:M.Domain}
    (s0:ZhuLevySlice Z w lam K D0 P0 R0)(s1:ZhuLevySlice Z w lam K D1 P1 R1)
    (same:∀ξ,M.mem ξ D0↔M.mem ξ D1):P0=P1:=
  Z.1.eq_of_same_members _ _ fun p=>⟨zhu_slice_sub_conditions Z s0 s1 (fun x=>(same x).mp) p,
    zhu_slice_sub_conditions Z s1 s0 (fun x=>(same x).mpr) p⟩

include Z ZX in
/-- Cofinal enlargement of an actual birth; literal real agreement
is proved from equality on every checked natural number. -/
theorem zhu_slice_birth_enlarge {w lam K D P R B Q T B1 Q1 T1:M.Domain}
    (j:FullMap M X)(hw:M.IsOmega w)
    (whole:ZhuLevySlice Z w lam K D P R)(s:ZhuLevySlice Z w lam K B Q T)
    (s1:ZhuLevySlice Z w lam K B1 Q1 T1)
    (sub:M.MemberSubset B B1)(sub1:M.MemberSubset B1 D)
    {G:M.Domain→Prop}(g:Generic_d M P R P G)
    (g0:Generic_d M Q T Q (fun p=>M.mem p Q∧G p))
    (i0:FullMap (extension_l M Z Q T Q (fun p=>M.mem p Q∧G p)) X)
    (ig0:∀a y,Gval_d M Q T Q (fun p=>M.mem p Q∧G p) a y→i0.map y=j.map a)
    (i:FullMap (extension_l M Z P R P G) X)
    (ig:∀a y,Gval_d M P R P G a y→i.map y=j.map a)
    {x:X.Domain}(xr:Fn0_d (j.map w) (j.map w) x)
    (birth:∃y,i0.map y=x):
    ∃ _g1:Generic_d M Q1 T1 Q1 (fun p=>M.mem p Q1∧G p),
    ∃ i1:FullMap (extension_l M Z Q1 T1 Q1 (fun p=>M.mem p Q1∧G p)) X,
      (∀a y,Gval_d M Q1 T1 Q1 (fun p=>M.mem p Q1∧G p) a y→i1.map y=j.map a)∧
      ∃y,i1.map y=x:=by
  let H0:=fun p=>M.mem p Q∧G p
  let H1:=fun p=>M.mem p Q1∧G p
  obtain ⟨g1,i1,_,i1g⟩:=zhu_levy_slice_stage Z hw sub1 s1 whole g
  have step:=zhu_levy_slice_stage Z hw sub s s1 g1
  have same:(fun p=>M.mem p Q∧H1 p)=H0:=funext fun p=>propext
    ⟨fun ⟨a,_,b⟩=>⟨a,b⟩,fun ⟨a,b⟩=>⟨a,zhu_slice_sub_conditions Z s s1 sub p a,b⟩⟩
  rw [same] at step
  obtain ⟨_,i00,_,i00g⟩:=step
  let a:=i1.composed i
  let b:=i00.composed a
  have ag t y (hy:Gval_d M Q1 T1 Q1 H1 t y):a.map y=j.map t:=ig _ _ (i1g _ _ hy)
  have bg t y (hy:Gval_d M Q T Q H0 t y):b.map y=j.map t:=ag _ _ (i00g _ _ hy)
  obtain ⟨v,vx⟩:=birth
  let E:=extension_l M Z Q T Q H0
  let ZE:=preserves_zf_l (s.poset Z) Z g0
  obtain ⟨p,pg⟩:=g0.inhabited
  obtain ⟨k0,ck,kf,ki⟩:=check_map_l (s.poset Z) Z g0 pg
  let k:FullMap M E:=⟨k0,ki,kf⟩
  have kg t:Gval_d M Q T Q H0 t (k.map t):=(gval_check_map_l (s.poset Z) Z g0 pg k0 ck t (k0 t)).mpr rfl
  have wp:i0.map (k.map w)=j.map w:=ig0 _ _ (kg w)
  have fn:Fn0_d (k.map w) (k.map w) v:=by
    apply (zhu_fn0_full_read ZE ZX i0).mpr
    rw [wp,vx]; exact xr
  have pins t (ht:E.mem t (k.map w)):i0.map t=b.map t:=by
    obtain ⟨n,_,rfl⟩:=(k.full w t).mp ht
    exact (ig0 _ _ (kg n)).trans (bg _ _ (kg n)).symm
  have eq:=zhu_full_function_equal ZE ZX i0 b fn pins pins
  exact ⟨g1,a,ag,i00.map v,eq.symm.trans vx⟩

#print axioms zhu_slice_birth_enlarge
end UltimateL.RouteCol
