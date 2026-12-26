import UBEffectiveQLiteralSource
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
set_option maxHeartbeats 4000000

include Z W ZE in
/-- The actual same-Q generic in two genuine high-rank sources,
using only the old-real Q-density law in the first source. -/
theorem eff_Q_literal_shared_value (i:FullMap M E)(j:FullMap N E)(AE:E.Models ZFC)
    {w R z H h F idx NP o Q V τ:M.Domain}{Q0 V0 τ0:N.Domain}{G:E.Domain}
    (src:EffLiteralQSource Z w R z H h F idx NP o Q V τ)
    (ord0:Cond_order_d N Q0 V0 Q0)(name0:Name_d N Q0 τ0)
    (pinQ:j.map Q0=i.map Q)(pinτ:j.map τ0=i.map τ)
    (gs:E.MemberSubset G (i.map Q))
    (gen:Generic_d M Q V Q (fun q=>E.mem (i.map q) G))
    (gen0:Generic_d N Q0 V0 Q0 (fun q=>E.mem (j.map q) G)):
    let X:=extension_l M Z Q V Q (fun q=>E.mem (i.map q) G)
    let Y:=extension_l N W Q0 V0 Q0 (fun q=>E.mem (j.map q) G)
    ∃r,E.IsSetFunctionFromTo JE r (i.map w) (i.map w)∧
      (∀c,M.mem c R→VpRudLe (i.map w) (i.map H) (i.map c) r)∧
      ∃s:FullMap X E,∃t:FullMap Y E,
        (∀x,ActualQValue Z i Q V Q G x (s.map x))∧
        (∀x,ActualQValue W j Q0 V0 Q0 G x (t.map x))∧
        (∀a y,Gval_d M Q V Q (fun q=>E.mem (i.map q) G) a y→s.map y=i.map a)∧
        (∀a y,Gval_d N Q0 V0 Q0 (fun q=>E.mem (j.map q) G) a y→t.map y=j.map a)∧
        ∃u v,Qval_d M Q V Q (fun q=>E.mem (i.map q) G) τ u∧
          Qval_d N Q0 V0 Q0 (fun q=>E.mem (j.map q) G) τ0 v∧s.map u=r∧t.map v=r:=by
  intro X Y
  obtain ⟨r,rf,votes,cov,s,lawS,ground,u,uv,ur⟩:=eff_Q_literal_named_source Z ZE i AE src gs gen
  have gs0:E.MemberSubset G (j.map Q0):=pinQ.symm ▸ gs
  obtain ⟨t,lawT⟩:=actual_generic_full_map W ZE j ord0 gs0 gen0
  have ground0 a y(h:Gval_d N Q0 V0 Q0 (fun q=>E.mem (j.map q) G) a y):t.map y=j.map a:=by
    obtain ⟨b,σ,bg,ck,ty⟩:=h
    exact checked_name_matches_ground_anchor ZE W j ord0 gs0 gen0 bg t lawT ck ty
  obtain ⟨v,vv⟩:=name_value_l (R:=V0) (z:=Q0) (U:=fun q=>E.mem (j.map q) G) name0
  obtain ⟨S,ts,ss⟩:=src.name.name
  obtain ⟨T,tt,st⟩:=name0
  obtain ⟨A,B,F0,er,ev,us⟩:=(vp_nv_actual_qvalue_iff Z ZE i src.cond gs gen s lawS ts ss uv (s.map u)).mpr rfl |>.2
  obtain ⟨L,C,D,el,ed,vt⟩:=(vp_nv_actual_qvalue_iff W ZE j ord0 gs0 gen0 t lawT tt st vv (t.map v)).mpr rfl |>.2
  have ss':Supp_d E (i.map Q) (i.map S):=(image_supp_l K ZE.1 i.map i.inj i.full).mp ss
  have st':Supp_d E (i.map Q) (j.map T):=pinQ ▸ (image_supp_l K0 ZE.1 j.map j.inj j.full).mp st
  have eq:=actual_support_values_cohere ZE gs ss' st' er el ev ed (i.map τ) (s.map u) (t.map v)
    us (pinτ ▸ vt)
  exact ⟨r,rf,cov,s,t,lawS,lawT,ground,ground0,u,v,uv,vv,ur,eq.symm.trans ur⟩

#print axioms eff_Q_literal_shared_value
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
