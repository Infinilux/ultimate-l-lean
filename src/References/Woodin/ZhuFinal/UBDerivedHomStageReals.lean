import UBDerivedHomBoundedBirth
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
set_option maxHeartbeats 6500000

include CW ZX in
theorem vp_stage_real_is_bounded (hw:W.IsOmega w)(ol:W.IsOrdinal lam)
    (high:Levy Z w lam K P R)(gen:Generic_d W P R P G)
    (eg:∀a,Gval_d W P R P G a (e.map a))
    (r:FullMap E X)(rg:∀a y,Gval_d W P R P G a y→r.map y=j.map a)
    (s:Stage){x:s.model.Domain}(fr:Fn0_d (s.j.map w) (s.j.map w) x):
    VpNativeBoundedReal Z j w lam f (r.map (s.i.map x)):=by
  let ZE:=preserves_zf_l (Levy.poset Z high) Z gen
  let ZS:=ZFC.models_zf_l s.zfc
  obtain ⟨B,cart⟩:=ZF.exists_cartesianProduct Z I w w
  have bx:=image_product_l (hEN := ZS.1) (hPN := KP.exists_pair (ZF.modelsKP ZS)) s.j.map s.j.inj s.j.full cart
  have sub:s.model.MemberSubset x (s.j.map B):=fun a ha=>(bx a).mpr (fr.1 a ha)
  obtain ⟨g,i,keep,ground⟩:=vp_native_stage_extension CW hw (ol.mem s.lt) (ol.transitive.memberSubset s.lt) high s.low gen
  have align a:i.map (s.j.map a)=e.map a:=(ground a _ (s.ground a)).unique_l (Levy.poset Z high) Z gen (eg a)
  have ix:i.map x=s.i.map x:=by
    apply ZE.1.eq_of_same_members
    intro u
    refine (i.full x u).trans ?_
    refine ((exists_congr fun a=>and_congr_right fun ha=>?_)).trans (s.i.full x u).symm
    obtain ⟨b,bb,rfl⟩:=(s.j.full B a).mp (sub a ha)
    rw [align b,s.square b]
  have fE:=image_fn0_weak_l (ZF.modelsKP ZS) ZE.1 s.i.map s.i.inj s.i.full fr
  have fX:=image_fn0_weak_l (ZF.modelsKP ZE) ZX.1 r.map r.inj r.full fE
  have wEq:r.map (s.i.map (s.j.map w))=j.map w:=by rw [s.square]; exact rg _ _ (eg _)
  refine (vp_native_bounded_quotient_iff CW ZX j hw ol high gen r rg (wEq ▸ fX)).mpr ?_
  exact ⟨s.α,s.K₀,s.P₀,s.R₀,s.lt,s.low,g,i,keep,ground,x,congrArg r.map ix⟩
#print axioms vp_stage_real_is_bounded
end UltimateL.HODSeat.RelativeDegree.Vopenka
