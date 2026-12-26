import UBEffectiveQLiteralOldCone
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.RouteCol UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Remark44.Bounded
open UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.HODSeat.RelativeDegree
open YesMetaZFC.Model.Forcing.Internal
variable {M E:Structure.{0}} (Z:M.Models ZF) (ZE:E.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "KE" => ZF.modelsKP ZE
local_alias "JE" => kp_pair_l KE
set_option maxHeartbeats 4000000

/-- Exact checked lower source requirements for the old-code Q
generic in high evaluated ZFC ranks. The original AD model is
used only to supply the finite true density law (which is then
absolute); all remaining fields are literal old-frame, old-real
closure, and actual poset/name reads. -/
structure EffLiteralQSource (w R z H h F idx NP o Q V τ:M.Domain):Prop where
  hw:M.IsOmega w
  ze:∀a,¬M.mem a z
  ow:M.mem o w
  typed:∀r,M.mem r R→M.IsSetFunctionFromTo J r w w
  ne:∃c,M.mem c R
  tr:M.TransitiveSet H
  rud:Rd_closed_d H
  wh:M.mem w H
  fh:M.mem F H
  nh:M.mem NP H
  ih:M.mem idx H
  hf:M.IsSetFunctionFromTo J h w H
  ho:M.IsSetSurjectiveOnto J h w H
  np:Npair_d J w NP
  space:Fseq_space_d J w w F
  low:∀u U,M.mem u R→Seed (M:=M) z u U→La_d U H∧La_d U h
  join:∀a b,M.mem a R→M.mem b R→∃u,M.mem u R∧RelLe z a u∧RelLe z b u
  closure:∀u U a,M.mem u R→Seed (M:=M) z u U→La_d U a→Fn0_d w w a→M.mem a R
  tests:EffQDenseTests Z w R H F NP Q V
  qr:∀T,M.mem T Q↔EffAnalyticOnly Z w R H F NP T∧EffOldTreeCode w R F idx o T
  order:∀T U,Rd_entry_d T U V↔M.mem T Q∧M.mem U Q∧EffAnalyticIncl Z R F NP T U
  cond:Cond_order_d M Q V Q
  top:M.mem F Q
  topAll:∀T,M.mem T Q→Rd_entry_d T F V
  name:EffDigitName Z w R F NP Q F τ

include Z ZE in
/-- Actual native Q-name, exact same old-domain coverage, no
full map from the original AD model and no all-ordinal premise. -/
theorem eff_Q_literal_named_source (e:FullMap M E)(AE:E.Models ZFC)
    {w R z H h F idx NP o Q V τ:M.Domain}{G:E.Domain}
    (src:EffLiteralQSource Z w R z H h F idx NP o Q V τ)
    (gs:E.MemberSubset G (e.map Q))
    (gen:Generic_d M Q V Q (fun q=>E.mem (e.map q) G)):
    let X:=extension_l M Z Q V Q (fun q=>E.mem (e.map q) G)
    ∃r,E.IsSetFunctionFromTo JE r (e.map w) (e.map w)∧
      (∀i v,Rd_entry_d (e.map i) (e.map v) r↔∃T,E.mem (e.map T) G∧EffDigitVote Z w R F NP T i v)∧
      (∀c,M.mem c R→VpRudLe (e.map w) (e.map H) (e.map c) r)∧
      ∃s:FullMap X E,
        (∀x,ActualQValue Z e Q V Q G x (s.map x))∧
        (∀a y,Gval_d M Q V Q (fun q=>E.mem (e.map q) G) a y→s.map y=e.map a)∧
        ∃u,Qval_d M Q V Q (fun q=>E.mem (e.map q) G) τ u∧s.map u=r:=by
  intro X
  have hw':E.IsOmega (e.map w):=image_omega_kp_l e.map e.inj e.full Z KE src.hw
  have qr T (tq:M.mem T Q):EffAnalyticOnly Z w R H F NP T:=((src.qr T).mp tq).1
  obtain ⟨r,rf,votes⟩:=eff_Q_literal_generic_real Z ZE e src.typed src.np src.ne src.tests qr src.order gs gen
  have cov c (cr:M.mem c R):VpRudLe (e.map w) (e.map H) (e.map c) r:=by
    obtain ⟨T,tg,good⟩:=eff_Q_hit_cone Z src.tests gen cr
    have tq: M.mem T Q:=(gen.proper T tg).1
    obtain ⟨x,t,xf,tf,rp,branch⟩:=eff_Q_literal_generic_branch Z ZE e src.hw
      (ZFC.dc_l JE AE hw') src.typed src.np src.ne src.space src.tests qr src.order gs gen rf votes tg
    exact eff_Q_literal_old_cone Z ZE e AE src.hw src.ze src.ow src.typed src.tr src.rud src.wh src.fh src.nh src.ih
      src.hf src.ho src.np src.low src.join src.closure (qr T tq).1 ((src.qr T).mp tq).2 cr good rf xf tf rp branch
  obtain ⟨s,law⟩:=actual_generic_full_map Z ZE e src.cond gs gen
  have ground a y(h:Gval_d M Q V Q (fun q=>E.mem (e.map q) G) a y):s.map y=e.map a:=by
    obtain ⟨b,σ,bg,ck,ty⟩:=h
    exact checked_name_matches_ground_anchor ZE Z e src.cond gs gen bg s law ck ty
  have bg:E.mem (e.map F) G:=by
    obtain ⟨T,tg⟩:=gen.inhabited
    exact gen.upward T F tg src.top (src.topAll T (gen.proper T tg).1)
  obtain ⟨u,uv,eq⟩:=eff_digit_name_value Z ZE e src.cond gen src.top src.name rf votes s
    (fun a σ v ck val=>ground a v ⟨F,σ,bg,ck,val⟩)
  exact ⟨r,rf,votes,cov,s,law,ground,u,uv,eq⟩

#print axioms eff_Q_literal_named_source
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
