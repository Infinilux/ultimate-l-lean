import ColumnZhuBornRankTailSign
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
variable {M N Y:Structure.{0}} (CM:M.Models ZFC)(CN:N.Models ZFC)
local_alias "Z"=>ZFC.models_zf_l CM
local_alias "ZN"=>ZFC.models_zf_l CN
local_alias "I"=>kp_pair_l (ZF.modelsKP Z)
local_alias "J"=>kp_pair_l (ZF.modelsKP ZN)
set_option maxHeartbeats 3800000

private theorem zhu_signed_transport (sign:Bool) {A B:Prop} (iff:A↔B)
    (h:if sign then A else ¬A):if sign then B else ¬B:=by
  cases sign
  · exact fun yes=>h (iff.mpr yes)
  · exact iff.mp h

/-- The actual original ground fields survive in the born-prefix
rank, and a genuine same-Rstar residual tail identification sends
the precise signed fixed query to the original symmetric collapse.
Only the same source packet and same query real are used. -/
theorem zhu_checked_born_tail_sign
    {w μ Vm η U P L o:M.Domain} {sign:Bool}
    (hw:M.IsOmega w)(empty:∀a,¬M.mem a o)
    (heights:M.IsSetFunctionFromTo I η w U)(prod:Fp_product_d Z w η P L)
    (rank:V_d I μ Vm)(wm:M.mem w μ)
    (ηD:M.mem η Vm)(UD:M.mem U Vm)(PD:M.mem P Vm)(LD:M.mem L Vm)
    (j:FullMap M N)
    (reg:N.IsRegularCardinal J (j.map μ))(str:N.IsStrongLimitCardinal J (j.map μ))
    (a:Fin 18→M.Domain)(s:Fin 9→M.Domain)
    {x:N.Domain}
    (read:ZhuRankQueryRead ZN (j.map μ) (j.map w) (j.map (s 8)) x sign)
    (ad:∀i,M.mem (a i) Vm)(sd:∀i,M.mem (s i) Vm)(we:a 0=w)
    (dp:Rt_tuple_d a (s 0))
    (sp:Rt_tuple_d (fun i:Fin 7=>s ⟨i.val,by omega⟩) (s 7))
    (outer:KPair_d M (s 8) η (s 0))
    {S k l n U0 B0 α β:M.Domain}
    (rows:VpPairPacket Z (s 1) S k∧VpPairPacket Z k (s 3) l∧
      VpPairPacket Z l U0 n∧VpPairPacket Z n B0 (a 8))
    (rowD:M.mem S Vm∧M.mem k Vm∧M.mem l Vm∧M.mem n Vm∧M.mem U0 Vm∧M.mem B0 Vm)
    (ze:∀x,¬M.mem x (s 2))
    (pins:EffQLowPins (s 2) (a 1) (a 2) α β)(aD:M.mem α Vm)(bD:M.mem β Vm)
    {r:N.Domain}(rp:Rp_name_d ZN (j.map w) (j.map η) (j.map P) r)
    {G:N.Domain→Prop}(gen:Generic_d N (j.map P) (j.map L) (j.map P) G)
    (e:FullMap N (extension_l N ZN (j.map P) (j.map L) (j.map P) G))
    (eg:∀c,Gval_d N (j.map P) (j.map L) (j.map P) G c (e.map c))
    {R:(extension_l N ZN (j.map P) (j.map L) (j.map P) G).Domain}
    (rv:Qval_d N (j.map P) (j.map L) (j.map P) G r R)
    (count:∃h:Nat→(extension_l N ZN (j.map P) (j.map L) (j.map P) G).Domain,Function.Surjective h)
    (t:FullMap (extension_l N ZN (j.map P) (j.map L) (j.map P) G) Y)
    (onto:Function.Surjective t.map)
    (u:FullMap M Y)(comm:∀c,t.map (e.map (j.map c))=u.map c)
    {Rstar y:Y.Domain}(same:t.map R=Rstar)(xy:t.map (e.map x)=y)
    (source:Formula.satisfies (⟨fun i=>[Rstar,u.map (s 7)].get i,fun _=>Rstar⟩:Env Y 2) zhuGTGSourceInner):
    if sign then Formula.satisfies (⟨fun i=>[Rstar,u.map (s 0),y].get i,fun _=>Rstar⟩:Env Y 3) zhuStableInnerFormula
    else ¬Formula.satisfies (⟨fun i=>[Rstar,u.map (s 0),y].get i,fun _=>Rstar⟩:Env Y 3) zhuStableInnerFormula:=by
  let E:=extension_l N ZN (j.map P) (j.map L) (j.map P) G
  have hw':N.IsOmega (j.map w):=image_omega_kp_l j.map j.inj j.full Z (ZF.modelsKP ZN) hw
  have fa:=image_function_l (hEN:=ZN.1) (hPN:=KP.exists_pair (ZF.modelsKP ZN)) j.map j.inj j.full heights
  have pd:=prod.ground_image_l Z ZN j.map j.inj j.full hw hw' heights
  have em (c:M.Domain) (cv:M.mem c Vm):N.mem (j.map c) read.V:=
    zhu_checked_rank_member Z ZN j rank read.rank cv
  have empty' c:¬N.mem c (j.map o):=fun h=>by
    obtain ⟨v,v0,_⟩:=(j.full o c).mp h
    exact empty v v0
  have ze' c:¬N.mem c (j.map (s 2)):=fun h=>by
    obtain ⟨v,v0,_⟩:=(j.full (s 2) c).mp h
    exact ze v v0
  let ρ0:Env E 2:=⟨fun i=>[R,e.map (j.map (s 7))].get i,fun _=>R⟩
  let τ0:Env Y 2:=⟨fun i=>[Rstar,u.map (s 7)].get i,fun _=>Rstar⟩
  have row0:(image_env_l t.map ρ0).bound=τ0.bound:=funext (Fin.cases same (Fin.cases (comm (s 7)) (fun i=>i.elim0)))
  have src:=((vp_surj_full_truth t onto zhuGTGSourceInner ρ0).trans
    (Formula.closed_env_l _ zhuGTGSourceInner_closed row0)).mpr source
  let ρ:Env E 3:=⟨fun i=>[R,e.map (j.map (s 0)),e.map x].get i,fun _=>R⟩
  have inner:if sign then Formula.satisfies ρ zhuStableInnerFormula else ¬Formula.satisfies ρ zhuStableInnerFormula:=by
    exact zhu_born_rank_tail_sign CN (w:=j.map w) (μ:=j.map μ) (η:=j.map η) (U:=j.map U)
      (P:=j.map P) (L:=j.map L) (r:=r) (o:=j.map o) (x:=x) (sign:=sign)
      hw' empty' fa pd rp gen e eg rv count reg str (j.mem.mpr wm)
      (fun i=>j.map (a i)) (fun i=>j.map (s i)) read (em _ ηD) (em _ UD) (em _ PD) (em _ LD)
      (fun i=>em _ (ad i)) (fun i=>em _ (sd i)) (congrArg j.map we)
      (zhu_trace_tuple_image j dp) (zhu_trace_tuple_image j sp) (image_kpair_l j.map j.full outer)
      ⟨vp_pair_packet_image ZN Z j rows.1,vp_pair_packet_image ZN Z j rows.2.1,
        vp_pair_packet_image ZN Z j rows.2.2.1,vp_pair_packet_image ZN Z j rows.2.2.2⟩
      ⟨em _ rowD.1,em _ rowD.2.1,em _ rowD.2.2.1,em _ rowD.2.2.2.1,em _ rowD.2.2.2.2.1,em _ rowD.2.2.2.2.2⟩
      ze' (eff_Q_low_pins_image Z ZN j pins) (em _ aD) (em _ bD) src
  let τ:Env Y 3:=⟨fun i=>[Rstar,u.map (s 0),y].get i,fun _=>Rstar⟩
  have row:(image_env_l t.map ρ).bound=τ.bound:=
    funext (Fin.cases same (Fin.cases (comm (s 0)) (Fin.cases xy (fun i=>i.elim0))))
  have bit:Formula.satisfies ρ zhuStableInnerFormula↔Formula.satisfies τ zhuStableInnerFormula:=
    (vp_surj_full_truth t onto zhuStableInnerFormula ρ).trans (Formula.closed_env_l _ zhuStableInnerFormula_closed row)
  exact zhu_signed_transport sign bit inner

#print axioms zhu_checked_born_tail_sign
end UltimateL.RouteCol
