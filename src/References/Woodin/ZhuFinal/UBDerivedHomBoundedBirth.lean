import UBDerivedHomTreeCode
import UBDerivedLevyBoundedSubset
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.RouteCol
open UltimateL.Intro.WeakCollapse UltimateL.Intro.WeakCollapse.OrdinaryMeasures
variable {W X:Structure.{0}} (CW:W.Models ZFC)(ZX:X.Models ZF)
local_alias "Z" => ZFC.models_zf_l CW
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {w lam K P R:W.Domain} {f:X.Domain}
variable (j:FullMap W X)
local notation "G" => (fun p=>X.mem (j.map p) f)
local_alias "E" => extension_l W Z P R P (fun p=>X.mem (j.map p) f)
variable (e:FullMap W E)
local notation "Stage" => OrdinaryHCStage (w:=w) (δ:=lam) CW e
set_option maxHeartbeats 7000000

include CW ZX in
theorem vp_native_bound_stage_of_subset (hw:W.IsOmega w)(ol:W.IsOrdinal lam)
    (high:Levy Z w lam K P R)(gen:Generic_d W P R P G)
    (eg:∀a,Gval_d W P R P G a (e.map a))
    (r:FullMap E X)(rg:∀a y,Gval_d W P R P G a y→r.map y=j.map a)
    {D:W.Domain}{x:X.Domain}(sub:X.MemberSubset x (j.map D))
    (hit:VpNativeBoundedValue Z j w lam f x):
    ∃ s:Stage,∃ y,r.map (s.i.map y)=x∧s.model.MemberSubset y (s.j.map D):=by
  obtain ⟨α,Y,C,L,αl,low,g,i,keep,ground,y,read⟩:=
    (vp_native_bounded_subset_quotient_iff CW ZX j hw ol high gen r rg sub).mp hit
  obtain ⟨b,bg⟩:=g.inhabited
  obtain ⟨k,ck,kf,ki⟩:=check_map_l (Levy.poset Z low) Z g bg
  have kg a :=(gval_check_map_l (Levy.poset Z low) Z g bg k ck a (k a)).mpr rfl
  have align a: i.map (k a)=e.map a:=(ground a _ (kg a)).unique_l (Levy.poset Z high) Z gen (eg a)
  let s:Stage:=⟨α,αl,Y,C,L,low,g,⟨k,ki,kf⟩,i,kg,align⟩
  have eq:r.map (s.i.map (s.j.map D))=j.map D:=by
    change r.map (i.map (k D))=j.map D
    rw [align]
    exact rg D _ (eg D)
  refine ⟨s,y,read,fun a ay=>?_⟩
  exact s.i.mem.mp (r.mem.mp (eq.symm ▸ sub _ (read ▸ r.mem.mpr (s.i.mem.mpr ay))))

include CW ZX in
theorem vp_native_bound_stage_of_real (hw:W.IsOmega w)(ol:W.IsOrdinal lam)
    (high:Levy Z w lam K P R)(gen:Generic_d W P R P G)
    (eg:∀a,Gval_d W P R P G a (e.map a))
    (r:FullMap E X)(rg:∀a y,Gval_d W P R P G a y→r.map y=j.map a)
    {x:X.Domain}(xf:Fn0_d (j.map w) (j.map w) x)
    (hit:VpNativeBoundedReal Z j w lam f x):
    ∃ s:Stage,∃ y,r.map (s.i.map y)=x∧Fn0_d (s.j.map w) (s.j.map w) y:=by
  obtain ⟨α,Y,C,L,αl,low,g,i,keep,ground,y,read⟩:=
    (vp_native_bounded_quotient_iff CW ZX j hw ol high gen r rg xf).mp hit
  obtain ⟨b,bg⟩:=g.inhabited
  obtain ⟨k,ck,kf,ki⟩:=check_map_l (Levy.poset Z low) Z g bg
  have kg a :=(gval_check_map_l (Levy.poset Z low) Z g bg k ck a (k a)).mpr rfl
  have align a: i.map (k a)=e.map a:=(ground a _ (kg a)).unique_l (Levy.poset Z high) Z gen (eg a)
  let s:Stage:=⟨α,αl,Y,C,L,low,g,⟨k,ki,kf⟩,i,kg,align⟩
  let ZS:=ZFC.models_zf_l s.zfc
  let ZE:=preserves_zf_l (Levy.poset Z high) Z gen
  have eq:r.map (s.i.map (s.j.map w))=j.map w:=by
    change r.map (i.map (k w))=j.map w
    rw [align]
    exact rg w _ (eg w)
  have re:Fn0_d (r.map (s.i.map (s.j.map w))) (r.map (s.i.map (s.j.map w))) (r.map (s.i.map y)):=by
    rw [eq]
    change Fn0_d (j.map w) (j.map w) (r.map (i.map y))
    rw [read]; exact xf
  refine ⟨s,y,read,?_⟩
  exact (rq_fn_image_l ZS ZE s.i.map s.i.inj s.i.full _ _ _).mpr
    ((rq_fn_image_l ZE ZX r.map r.inj r.full _ _ _).mpr re)

include CW in
theorem vp_native_stage_pair_merge (ZE:E.Models ZF)(hw:W.IsOmega w)(ol:W.IsOrdinal lam)
    (s t:Stage){B C:W.Domain}{x:s.model.Domain}{y:t.model.Domain}
    (xs:s.model.MemberSubset x (s.j.map B))(ys:t.model.MemberSubset y (t.j.map C)):
    ∃ v:Stage, W.MemberSubset s.α v.α∧W.MemberSubset t.α v.α∧
      ∃ a b, v.model.MemberSubset a (v.j.map B)∧v.model.MemberSubset b (v.j.map C)∧
        v.i.map a=s.i.map x∧v.i.map b=t.i.map y:=by
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (ol.mem s.lt) (ol.mem t.lt) with eq|lt|gt
  · have st:W.MemberSubset s.α t.α:=fun a ha=>eq ▸ ha
    obtain ⟨h,hn⟩:=same_names_between s t ol hw st
    exact ⟨t,st,fun _ h=>h,h.map x,y,hn.1 B ▸ (image_subset_iff_l h.map h.inj h.full).mpr xs,ys,
      maps_on_checked_subsets s t ZE h hn.1 xs,rfl⟩
  · have st:W.MemberSubset s.α t.α:=(ol.mem t.lt).transitive.memberSubset lt
    obtain ⟨h,hn⟩:=same_names_between s t ol hw st
    exact ⟨t,st,fun _ h=>h,h.map x,y,hn.1 B ▸ (image_subset_iff_l h.map h.inj h.full).mpr xs,ys,
      maps_on_checked_subsets s t ZE h hn.1 xs,rfl⟩
  · have ts:W.MemberSubset t.α s.α:=(ol.mem s.lt).transitive.memberSubset gt
    obtain ⟨h,hn⟩:=same_names_between t s ol hw ts
    exact ⟨s,fun _ h=>h,ts,x,h.map y,xs,hn.1 C ▸ (image_subset_iff_l h.map h.inj h.full).mpr ys,
      rfl,maps_on_checked_subsets t s ZE h hn.1 ys⟩
#print axioms vp_native_bound_stage_of_subset
#print axioms vp_native_bound_stage_of_real
#print axioms vp_native_stage_pair_merge
end UltimateL.HODSeat.RelativeDegree.Vopenka
