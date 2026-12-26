import UBDerivedLevySliceBirth
import UBDerivedLevyBoundedQuotients
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.HODSeat.RelativeDegree.Vopenka
variable {M X:Structure.{0}} (CM:M.Models ZFC)(ZX:X.Models ZF)
local_alias "Z" => ZFC.models_zf_l CM
set_option maxHeartbeats 8500000
include CM ZX in
theorem zhu_standard_birth_iff (j:FullMap M X){w lam K P R:M.Domain}{f x:X.Domain}
    (hw:M.IsOmega w)(ol:M.IsOrdinal lam)(high:Levy Z w lam K P R)
    (gen:Generic_d M P R P (fun p=>X.mem (j.map p) f))
    (r:FullMap (extension_l M Z P R P (fun p=>X.mem (j.map p) f)) X)
    (rg:∀a y,Gval_d M P R P (fun p=>X.mem (j.map p) f) a y→r.map y=j.map a):
    VpNativeBoundedReal Z j w lam f x↔ZhuSliceBirth Z j w lam K lam (fun p=>X.mem (j.map p) f) x:=by
  constructor
  · intro h
    have xr:=h.1
    obtain ⟨β,L,Q,T,βl,low,g,i,_,ig,y,yx⟩:=(vp_native_bounded_quotient_iff CM ZX j hw ol high gen r rg xr).mp h
    have sub:=ol.transitive.memberSubset βl
    exact ⟨xr,β,β,Q,T,βl,fun ξ=>⟨fun h=>⟨sub _ h,h⟩,fun h=>h.2⟩,
      zhu_levy_prefix_slice Z ol (ol.mem βl) sub high.positions low,g,i.composed r,
      fun a y h=>rg _ _ (ig a y h),y,yx⟩
  · rintro ⟨xr,β,B,Q,T,βl,Bread,s,g,i,ig,y,yx⟩
    obtain ⟨L,Q1,T1,low⟩:=levy_exists Z w β
    have sub:=ol.transitive.memberSubset βl
    let s1:=zhu_levy_prefix_slice Z ol (ol.mem βl) sub high.positions low
    have eqQ:Q1=Q:=zhu_slice_equal_conditions Z s1 s (fun ξ=>((Bread ξ).trans ⟨fun h=>h.2,fun h=>⟨sub _ h,h⟩⟩).symm)
    subst Q1
    let H:=fun p=>M.mem p Q∧X.mem (j.map p) f
    have cong p q (_:M.mem p Q) (_:M.mem q Q):Entry_d M p q T↔Entry_d M p q T1:=(s.order p q).trans (s1.order p q).symm
    have gg:Generic_d M Q T1 Q H:=(generic_order_l cong H).mp g
    have iso:=extension_order_congr_l Z (z:=Q) (G:=H) cong
    obtain ⟨ff,onto,over⟩:=zhu_residual_iso_full iso.symm_l
    obtain ⟨v,vv⟩:=onto y
    obtain ⟨A,ar⟩:=KP.intersection_exists_d (ZF.modelsKP ZX) (j.map Q) f
    have as:X.MemberSubset A (j.map Q):=fun u hu=>((ar u).mp hu).1
    have read p: X.mem (j.map p) A↔H p:=(ar (j.map p)).trans (and_congr j.mem Iff.rfl)
    have eq:(fun p=>X.mem (j.map p) A)=H:=funext fun p=>propext (read p)
    have step:∃ _g:Generic_d M Q T1 Q H,∃ e:FullMap (extension_l M Z Q T1 Q H) X,
      (∀ a y,Gval_d M Q T1 Q H a y→e.map y=j.map a)∧∃y,e.map y=x:=
      ⟨gg,ff.composed i,fun a y h=>ig _ _ ((over a y).mp h),v,(congrArg i.map vv).trans yx⟩
    rw [←eq] at step
    obtain ⟨gg',e,eg,ex⟩:=step
    obtain ⟨V,τ,τV,supp,val⟩:=(vp_named_real_image_iff Z ZX j hw xr (Levy.poset Z low) as gg' e eg).mpr ex
    exact ⟨xr,β,L,Q,T1,A,V,τ,βl,low,as,read,τV,supp,val⟩
#print axioms zhu_standard_birth_iff
end UltimateL.RouteCol
