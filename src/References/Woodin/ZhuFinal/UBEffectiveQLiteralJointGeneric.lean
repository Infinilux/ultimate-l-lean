import UBEffectiveQLiteralShared
import UBEffectiveJointLiteralGeneric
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
/-- A common actual ambient generic over the literal old-code poset
gives both native extensions with the same literal name value.
The common ranks may have completely different ordinal heights.
Every old effective real is covered using the reflected literal
Q tests and genuine L(u)-closure of the symmetric real domain. -/
theorem eff_Q_literal_joint_generic
    (i:FullMap M Y)(j:FullMap N Y)(CY:Y.Models ZFC)
    {w R z H h F idx NP o Q V τ:M.Domain}{Q0 V0 τ0:N.Domain}{QY VY:Y.Domain}{G:Y.Domain→Prop}
    (src:EffLiteralQSource Z w R z H h F idx NP o Q V τ)(order0:Cond_order_d N Q0 V0 Q0)
    (ordY:Cond_order_d Y QY VY QY)
    (iq:i.map Q=QY)(jq:j.map Q0=QY)(iv:i.map V=VY)(jv:j.map V0=VY)
    (pinτ:j.map τ0=i.map τ)(name0:Name_d N Q0 τ0)
    (genY:Generic_d Y QY VY QY G):
    let E:=extension_l Y ZY QY VY QY G
    ∃e:FullMap Y E,∃G1:E.Domain,
      (∀p,G p↔E.mem (e.map p) G1)∧
      let im:=i.composed e
      let jm:=j.composed e
      let GM:=fun q=>E.mem (im.map q) G1
      let GN:=fun q=>E.mem (jm.map q) G1
      ∃(_genM:Generic_d M Q V Q GM)(_genN:Generic_d N Q0 V0 Q0 GN),
        let X:=extension_l M Z Q V Q GM
        let X0:=extension_l N W Q0 V0 Q0 GN
        ∃r,E.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (preserves_zf_l ordY ZY genY))) r (im.map w) (im.map w)∧
          (∀c,M.mem c R→VpRudLe (im.map w) (im.map H) (im.map c) r)∧
          ∃s:FullMap X E,∃t:FullMap X0 E,
            (∀x,ActualQValue Z im Q V Q G1 x (s.map x))∧
            (∀x,ActualQValue W jm Q0 V0 Q0 G1 x (t.map x))∧
            (∀a y,Gval_d M Q V Q GM a y→s.map y=im.map a)∧
            (∀a y,Gval_d N Q0 V0 Q0 GN a y→t.map y=jm.map a)∧
            ∃u v,Qval_d M Q V Q GM τ u∧Qval_d N Q0 V0 Q0 GN τ0 v∧s.map u=r∧t.map v=r:=by
  intro E
  let ZE:=preserves_zf_l ordY ZY genY
  have AE:E.Models ZFC:=preserves_zfc_l ordY CY genY
  obtain ⟨p,pg⟩:=genY.inhabited
  obtain ⟨em,checks,ef,ei,_⟩:=check_map_ordinals_l ordY ZY genY pg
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
  refine ⟨e,G1,rg,genM,genN,?_⟩
  exact eff_Q_literal_shared_value Z W ZE im jm AE src order0 name0 (congrArg e.map (jq.trans iq.symm))
    (congrArg e.map pinτ) gsub genM genN

#print axioms eff_Q_literal_joint_generic
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
