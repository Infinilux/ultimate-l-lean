import UBEffectiveNamedSource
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
/-- The same old-real-coded generic has literally the same named real
in two actual native forcing extensions. The second ground need not
satisfy AD and can have extra reals. -/
theorem eff_shared_named_value (i:FullMap M E)(j:FullMap N E)(AE:E.Models ZFC)
    {w R z H h F idx L A NP D b C U P O Q V k τ:M.Domain}
    {w0 R0 F0 NP0 Q0 V0 τ0:N.Domain}{G:E.Domain}
    (src:EffCommonAnalyticSource Z w R z H h F idx L A NP D b C U P O Q V k)
    (top:M.mem F Q)(name:EffDigitName Z w R F NP Q F τ)
    (top0:N.mem F0 Q0)(name0:EffDigitName W w0 R0 F0 NP0 Q0 F0 τ0)
    (typed:∀r,N.mem r R0→N.IsSetFunctionFromTo I r w0 w0)(np0:Npair_d I w0 NP0)
    (order0:Cond_order_d N Q0 V0 Q0)
    (pinw:j.map w0=i.map w)(pinR:j.map R0=i.map R)(pinF:j.map F0=i.map F)
    (pinN:j.map NP0=i.map NP)(pinQ:j.map Q0=i.map Q)
    (ords:∀a,E.IsOrdinal a→∃b,M.IsOrdinal b∧i.map b=a)
    (ords0:∀a,E.IsOrdinal a→∃b,N.IsOrdinal b∧j.map b=a)
    (gsub:E.MemberSubset G (i.map Q))
    (gen:Generic_d M Q V Q (fun q=>E.mem (i.map q) G))
    (gen0:Generic_d N Q0 V0 Q0 (fun q=>E.mem (j.map q) G)):
    let X:=extension_l M Z Q V Q (fun q=>E.mem (i.map q) G)
    let Y:=extension_l N W Q0 V0 Q0 (fun q=>E.mem (j.map q) G)
    ∃G0 r,E.MemberSubset G0 (i.map P)∧
      Generic_d M P O P (fun p=>E.mem (i.map p) G0)∧
      E.IsSetFunctionFromTo JE r (i.map w) (i.map w)∧
      (∀n v,Rd_entry_d (i.map n) (i.map v) r↔M.mem n w∧
        ∃p,E.mem (i.map p) G0∧∀x,M.mem x p→Rd_entry_d n v x)∧
      (∀c,M.mem c R→VpRudLe (i.map w) (i.map H) (i.map c) r)∧
      ∃s:FullMap X E,∃t:FullMap Y E,
        (∀a y,Gval_d M Q V Q (fun q=>E.mem (i.map q) G) a y→s.map y=i.map a)∧
        (∀a y,Gval_d N Q0 V0 Q0 (fun q=>E.mem (j.map q) G) a y→t.map y=j.map a)∧
        (∀a,E.IsOrdinal a→∃x,s.map x=a)∧(∀a,E.IsOrdinal a→∃y,t.map y=a)∧
        ∃u v,Qval_d M Q V Q (fun q=>E.mem (i.map q) G) τ u∧
          Qval_d N Q0 V0 Q0 (fun q=>E.mem (j.map q) G) τ0 v∧s.map u=r∧t.map v=r:=by
  intro X Y
  have hw':E.IsOmega (i.map w):=image_omega_kp_l i.map i.inj i.full Z KE src.real.1
  obtain ⟨G0,r,ss,readG,gg,rf,read,cov⟩:=eff_analytic_generic_coverage Z ZE i AE
    src.real hw' src.ze ords src.base src.nh src.np src.hf src.ho src.low src.B src.ul src.cc src.cone
    src.br src.cr src.pc src.order src.qr src.kf src.body src.refl src.dense gsub gen
  obtain ⟨s,lawS⟩:=actual_generic_full_map Z ZE i src.qcond gsub gen
  have ground a y(h:Gval_d M Q V Q (fun q=>E.mem (i.map q) G) a y):s.map y=i.map a:=by
    obtain ⟨b1,σ,bg,ck,ty⟩:=h
    exact checked_name_matches_ground_anchor ZE Z i src.qcond gsub gen bg s lawS ck ty
  have votes:=eff_digit_votes Z ZE i rf src.kf src.body readG gsub read
  have bg:E.mem (i.map F) G:=by
    obtain ⟨T,Tg⟩:=gen.inhabited
    exact gen.upward T F Tg top ((src.qorder T F).mpr ⟨(gen.proper T Tg).1,top,fun y yr hit=>by
      obtain ⟨x,xr,t,tr,rp,br⟩:=hit
      exact ⟨x,xr,t,tr,rp,fun _ h _=>h⟩⟩)
  obtain ⟨u,uv,ue⟩:=eff_digit_name_value Z ZE i src.qcond gen top name rf votes s
    (fun a σ v ck val=>ground a v ⟨F,σ,bg,ck,val⟩)
  have gsub0:E.MemberSubset G (j.map Q0):=pinQ.symm ▸ gsub
  obtain ⟨t,law⟩:=actual_generic_full_map W ZE j order0 gsub0 gen0
  have ground0 a y(h:Gval_d N Q0 V0 Q0 (fun q=>E.mem (j.map q) G) a y):t.map y=j.map a:=by
    obtain ⟨b1,σ,bg,ck,ty⟩:=h
    exact checked_name_matches_ground_anchor ZE W j order0 gsub0 gen0 bg t law ck ty
  have ov a (oa:E.IsOrdinal a):∃x,s.map x=a:=by
    obtain ⟨b,ob,rfl⟩:=ords a oa
    obtain ⟨x,xv⟩:=gval_exists_l Z gen b
    exact ⟨x,ground b x xv⟩
  have ov0 a (oa:E.IsOrdinal a):∃y,t.map y=a:=by
    obtain ⟨b,ob,rfl⟩:=ords0 a oa
    obtain ⟨y,yv⟩:=gval_exists_l W gen0 b
    exact ⟨y,ground0 b y yv⟩
  have rf0:E.IsSetFunctionFromTo JE r (j.map w0) (j.map w0):=pinw.symm ▸ rf
  have bg0:E.mem (j.map F0) G:=pinF.symm ▸ bg
  have votes0 n v:Rd_entry_d (j.map n) (j.map v) r↔∃T,E.mem (j.map T) G∧EffDigitVote W w0 R0 F0 NP0 T n v:=by
    constructor
    · intro nv
      obtain ⟨n1,nw,en⟩:=(i.full w (j.map n)).mp (rf.input_mem_of_pairMember nv)
      obtain ⟨v1,vw,ev⟩:=(i.full w (j.map v)).mp (rf.output_mem_of_pairMember nv)
      obtain ⟨T,Tg,vt⟩:=(votes n1 v1).mp (en.symm ▸ ev.symm ▸ nv)
      obtain ⟨T0,tq,et⟩:=(j.full Q0 (i.map T)).mp (pinQ.symm ▸ gsub _ Tg)
      have vv:= (eff_digit_vote_image ZE Z i (fun r rr=>(src.real.2 r).mp rr) src.np).mp vt
      have vv0:EffDigitVote ZE (j.map w0) (j.map R0) (j.map F0) (j.map NP0) (j.map T0) (j.map n) (j.map v):=
        pinw.symm ▸ pinR.symm ▸ pinF.symm ▸ pinN.symm ▸ et.symm ▸ en ▸ ev ▸ vv
      exact ⟨T0,et.symm ▸ Tg,(eff_digit_vote_image ZE W j typed np0).mpr vv0⟩
    · rintro ⟨T0,Tg,vt⟩
      obtain ⟨n1,nw,en⟩:=(i.full w (j.map n)).mp (pinw ▸ j.mem.mpr vt.1)
      obtain ⟨v1,vw,ev⟩:=(i.full w (j.map v)).mp (pinw ▸ j.mem.mpr vt.2.1)
      obtain ⟨T,tq,et⟩:=(i.full Q (j.map T0)).mp (gsub _ Tg)
      have vv:= (eff_digit_vote_image ZE W j typed np0).mp vt
      have vv1:EffDigitVote ZE (i.map w) (i.map R) (i.map F) (i.map NP) (i.map T) (i.map n1) (i.map v1):=
        pinw ▸ pinR ▸ pinF ▸ pinN ▸ et.symm ▸ en.symm ▸ ev.symm ▸ vv
      exact en ▸ ev ▸ (votes n1 v1).mpr ⟨T,et.symm ▸ Tg,(eff_digit_vote_image ZE Z i (fun r rr=>(src.real.2 r).mp rr) src.np).mpr vv1⟩
  obtain ⟨v,vv,ve⟩:=eff_digit_name_value W ZE j order0 gen0 top0 name0 rf0 votes0 t
    (fun a σ v ck val=>ground0 a v ⟨F0,σ,bg0,ck,val⟩)
  exact ⟨G0,r,ss,gg,rf,read,cov,s,t,ground,ground0,ov,ov0,u,v,uv,vv,ue,ve⟩

#print axioms eff_shared_named_value
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
