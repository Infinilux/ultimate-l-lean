import UBEffectiveJointGeneric
import UBDerivedNameBridge
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.RouteCol UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Remark44.Bounded
open UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.HODSeat.RelativeDegree
open YesMetaZFC.Model.Forcing.Internal
variable {M N E:Structure.{0}} (Z:M.Models ZF) (W:N.Models ZF) (ZE:E.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "K0" => ZF.modelsKP W
local_alias "I" => kp_pair_l K0
local_alias "KE" => ZF.modelsKP ZE
local_alias "JE" => kp_pair_l KE
set_option maxHeartbeats 3500000

include Z W ZE in
/-- The two actual native quotient interpretations of the same
literal supported name and the same accepted condition set are
identical in their common actual background. No all-ordinal map
from either ground or forcing extension is asserted. -/
theorem eff_literal_shared_value
    (i:FullMap M E)(j:FullMap N E)
    {Q V τ:M.Domain}{Q0 V0 τ0:N.Domain}{G:E.Domain}
    (order:Cond_order_d M Q V Q)(order0:Cond_order_d N Q0 V0 Q0)
    (pinQ:j.map Q0=i.map Q)(pinτ:j.map τ0=i.map τ)
    (name:Name_d M Q τ)(name0:Name_d N Q0 τ0)
    (gs:E.MemberSubset G (i.map Q))
    (gen:Generic_d M Q V Q (fun q=>E.mem (i.map q) G))
    (gen0:Generic_d N Q0 V0 Q0 (fun q=>E.mem (j.map q) G)):
    let X:=extension_l M Z Q V Q (fun q=>E.mem (i.map q) G)
    let Y:=extension_l N W Q0 V0 Q0 (fun q=>E.mem (j.map q) G)
    ∃s:FullMap X E,∃t:FullMap Y E,
      (∀x,ActualQValue Z i Q V Q G x (s.map x))∧
      (∀x,ActualQValue W j Q0 V0 Q0 G x (t.map x))∧
      (∀a y,Gval_d M Q V Q (fun q=>E.mem (i.map q) G) a y→s.map y=i.map a)∧
      (∀a y,Gval_d N Q0 V0 Q0 (fun q=>E.mem (j.map q) G) a y→t.map y=j.map a)∧
      ∃u v,Qval_d M Q V Q (fun q=>E.mem (i.map q) G) τ u∧
        Qval_d N Q0 V0 Q0 (fun q=>E.mem (j.map q) G) τ0 v∧s.map u=t.map v:=by
  intro X Y
  have gs0:E.MemberSubset G (j.map Q0):=pinQ.symm ▸ gs
  obtain ⟨s,lawS⟩:=actual_generic_full_map Z ZE i order gs gen
  obtain ⟨t,lawT⟩:=actual_generic_full_map W ZE j order0 gs0 gen0
  have ground a y(h:Gval_d M Q V Q (fun q=>E.mem (i.map q) G) a y):s.map y=i.map a:=by
    obtain ⟨b,σ,bg,ck,ty⟩:=h
    exact checked_name_matches_ground_anchor ZE Z i order gs gen bg s lawS ck ty
  have ground0 a y(h:Gval_d N Q0 V0 Q0 (fun q=>E.mem (j.map q) G) a y):t.map y=j.map a:=by
    obtain ⟨b,σ,bg,ck,ty⟩:=h
    exact checked_name_matches_ground_anchor ZE W j order0 gs0 gen0 bg t lawT ck ty
  obtain ⟨u,uv⟩:=name_value_l (R:=V) (z:=Q) (U:=fun q=>E.mem (i.map q) G) name
  obtain ⟨v,vv⟩:=name_value_l (R:=V0) (z:=Q0) (U:=fun q=>E.mem (j.map q) G) name0
  obtain ⟨S,ts,ss⟩:=name
  obtain ⟨T,tt,st⟩:=name0
  obtain ⟨R,B,F,er,ev,ur⟩:=(vp_nv_actual_qvalue_iff Z ZE i order gs gen s lawS ts ss uv (s.map u)).mpr rfl |>.2
  obtain ⟨L,C,D,el,ed,vr⟩:=(vp_nv_actual_qvalue_iff W ZE j order0 gs0 gen0 t lawT tt st vv (t.map v)).mpr rfl |>.2
  have ss':Supp_d E (i.map Q) (i.map S):=(image_supp_l K ZE.1 i.map i.inj i.full).mp ss
  have st':Supp_d E (i.map Q) (j.map T):=pinQ ▸ (image_supp_l K0 ZE.1 j.map j.inj j.full).mp st
  have eq:=actual_support_values_cohere ZE gs ss' st' er el ev ed (i.map τ) (s.map u) (t.map v)
    ur (pinτ ▸ vr)
  exact ⟨s,t,lawS,lawT,ground,ground0,u,v,uv,vv,eq⟩

#print axioms eff_literal_shared_value
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
