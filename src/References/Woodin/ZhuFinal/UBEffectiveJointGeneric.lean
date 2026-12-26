import UBEffectiveJointPoset
import UBPointedZFEnvelope
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.RouteCol UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Remark44.Bounded
open UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.HODSeat.RelativeDegree
open YesMetaZFC.Model.Forcing.Internal
variable {M N Y:Structure.{0}} (Z:M.Models ZF) (W:N.Models ZF) (ZY:Y.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "K0" => ZF.modelsKP W
local_alias "I" => kp_pair_l K0
local_alias "KY" => ZF.modelsKP ZY
local_alias "JY" => kp_pair_l KY
set_option maxHeartbeats 4500000

include Z W ZY in
/-- One genuine native generic over the actual common ZFC ambient
supplies BOTH native forcing generics and their identical named generator.
The common forcing can be used through any particular literal condition. -/
theorem eff_joint_generic_of_ambient (i:FullMap M Y)(j:FullMap N Y)(CY:Y.Models ZFC)
    {w R z H h F idx L A NP D b C U P O Q V k τ:M.Domain}
    {w0 R0 F0 NP0 Q0 V0 τ0:N.Domain}{QY VY:Y.Domain}{G:Y.Domain→Prop}
    (src:EffCommonAnalyticSource Z w R z H h F idx L A NP D b C U P O Q V k)
    (top:M.mem F Q)(name:EffDigitName Z w R F NP Q F τ)
    (top0:N.mem F0 Q0)(name0:EffDigitName W w0 R0 F0 NP0 Q0 F0 τ0)
    (typed:∀r,N.mem r R0→N.IsSetFunctionFromTo I r w0 w0)(np0:Npair_d I w0 NP0)
    (order0:Cond_order_d N Q0 V0 Q0)(ordY:Cond_order_d Y QY VY QY)
    (pinw:j.map w0=i.map w)(pinR:j.map R0=i.map R)(pinF:j.map F0=i.map F)
    (pinN:j.map NP0=i.map NP)
    (iq:i.map Q=QY)(jq:j.map Q0=QY)(iv:i.map V=VY)(jv:j.map V0=VY)
    (ordsi:∀a,Y.IsOrdinal a→∃b,M.IsOrdinal b∧i.map b=a)
    (ordsj:∀a,Y.IsOrdinal a→∃b,N.IsOrdinal b∧j.map b=a)
    (genY:Generic_d Y QY VY QY G):
    let E:=extension_l Y ZY QY VY QY G
    let ZE:=preserves_zf_l ordY ZY genY
    ∃e:FullMap Y E,∃G1:E.Domain,
      (∀p,G p↔E.mem (e.map p) G1)∧
      let im:=i.composed e
      let jm:=j.composed e
      let GM:=fun q=>E.mem (im.map q) G1
      let GN:=fun q=>E.mem (jm.map q) G1
      ∃(_genM:Generic_d M Q V Q GM)(_genN:Generic_d N Q0 V0 Q0 GN),
        let X:=extension_l M Z Q V Q GM
        let X0:=extension_l N W Q0 V0 Q0 GN
        ∃G0 r,E.MemberSubset G0 (im.map P)∧
          Generic_d M P O P (fun p=>E.mem (im.map p) G0)∧
          E.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP ZE)) r (im.map w) (im.map w)∧
          (∀n v,Rd_entry_d (im.map n) (im.map v) r↔M.mem n w∧
            ∃p,E.mem (im.map p) G0∧∀x,M.mem x p→Rd_entry_d n v x)∧
          (∀c,M.mem c R→VpRudLe (im.map w) (im.map H) (im.map c) r)∧
          ∃s:FullMap X E,∃t:FullMap X0 E,
            (∀a y,Gval_d M Q V Q GM a y→s.map y=im.map a)∧
            (∀a y,Gval_d N Q0 V0 Q0 GN a y→t.map y=jm.map a)∧
            (∀a,E.IsOrdinal a→∃x,s.map x=a)∧(∀a,E.IsOrdinal a→∃y,t.map y=a)∧
            ∃u v,Qval_d M Q V Q GM τ u∧Qval_d N Q0 V0 Q0 GN τ0 v∧s.map u=r∧t.map v=r:=by
  intro E ZE
  have AE:E.Models ZFC:=preserves_zfc_l ordY CY genY
  obtain ⟨p,pg⟩:=genY.inhabited
  obtain ⟨em,checks,ef,ei,ord⟩:=check_map_ordinals_l ordY ZY genY pg
  let e:FullMap Y E:=⟨em,ei,ef⟩
  have base a:Gval_d Y QY VY QY G a (e.map a):=(gval_check_map_l ordY ZY genY pg e.map checks a (e.map a)).mpr rfl
  obtain ⟨G1,hr,_⟩:=genY.value_set_l ZY ordY e.map base
  have rg p:G p↔E.mem (e.map p) G1:=⟨fun pg=>(hr _).mpr ⟨p,pg,rfl⟩,fun h=>by
    obtain ⟨q,qg,eq⟩:=(hr _).mp h
    exact e.inj eq ▸ qg⟩
  let im:=i.composed e
  let jm:=j.composed e
  let GM:=fun q=>E.mem (im.map q) G1
  let GN:=fun q=>E.mem (jm.map q) G1
  have gM:Generic_d M Q V Q (fun q=>G (i.map q)):=vp_generic_reflect ZY Z i iq
    (fun a b _ _=>iv ▸ image_entry_iff_l i.map i.inj i.full (KP.exists_pair K) ZY.1 a b V) genY
  have gN:Generic_d N Q0 V0 Q0 (fun q=>G (j.map q)):=vp_generic_reflect ZY W j jq
    (fun a b _ _=>jv ▸ image_entry_iff_l j.map j.inj j.full (KP.exists_pair K0) ZY.1 a b V0) genY
  have eqM:GM=(fun q=>G (i.map q)):=funext fun q=>propext (rg (i.map q)).symm
  have eqN:GN=(fun q=>G (j.map q)):=funext fun q=>propext (rg (j.map q)).symm
  have genM:Generic_d M Q V Q GM:=eqM.symm ▸ gM
  have genN:Generic_d N Q0 V0 Q0 GN:=eqN.symm ▸ gN
  have gsub:E.MemberSubset G1 (im.map Q):=by
    intro p pp
    obtain ⟨q,qg,rfl⟩:=(hr p).mp pp
    exact (congrArg e.map iq).symm ▸ e.mem.mpr (genY.proper q qg).1
  have ordim a (oa:E.IsOrdinal a):∃b,M.IsOrdinal b∧im.map b=a:=by
    obtain ⟨b,ob,rfl⟩:=(ord a).mp oa
    obtain ⟨c,oc,eq⟩:=ordsi b ob
    exact ⟨c,oc,congrArg e.map eq⟩
  have ordjm a (oa:E.IsOrdinal a):∃b,N.IsOrdinal b∧jm.map b=a:=by
    obtain ⟨b,ob,rfl⟩:=(ord a).mp oa
    obtain ⟨c,oc,eq⟩:=ordsj b ob
    exact ⟨c,oc,congrArg e.map eq⟩
  refine ⟨e,G1,rg,genM,genN,?_⟩
  exact eff_shared_named_value Z W ZE im jm AE src top name top0 name0 typed np0 order0
    (congrArg e.map pinw) (congrArg e.map pinR) (congrArg e.map pinF) (congrArg e.map pinN)
    (congrArg e.map (jq.trans iq.symm)) ordim ordjm gsub genM genN

#print axioms eff_joint_generic_of_ambient
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
