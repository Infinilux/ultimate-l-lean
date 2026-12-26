import UBEffectiveQLiteralHits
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
set_option maxHeartbeats 4500000

include Z ZE in
/-- Direct actual generic real of the old-code Q, with no larger
positive-body forcing or original AD-model embedding. -/
theorem eff_Q_literal_generic_real (e:FullMap M E)
    {w R H F NP Q V:M.Domain}{G:E.Domain}
    (typed:∀y,M.mem y R→M.IsSetFunctionFromTo J y w w)
    (np:Npair_d J w NP)(ne:∃c,M.mem c R)
    (tests:EffQDenseTests Z w R H F NP Q V)
    (qr:∀T,M.mem T Q→EffAnalyticOnly Z w R H F NP T)
    (order:∀T U,Rd_entry_d T U V↔M.mem T Q∧M.mem U Q∧EffAnalyticIncl Z R F NP T U)
    (gs:E.MemberSubset G (e.map Q))
    (gen:Generic_d M Q V Q (fun q=>E.mem (e.map q) G)):
    ∃r,E.IsSetFunctionFromTo JE r (e.map w) (e.map w)∧
      ∀i v,Rd_entry_d (e.map i) (e.map v) r↔
        ∃T,E.mem (e.map T) G∧EffDigitVote Z w R F NP T i v:=by
  let W:=e.map w
  let RR:=e.map R
  let FF:=e.map F
  let N:=e.map NP
  obtain ⟨A,ap⟩:=ZF.exists_cartesianProduct ZE JE W W
  obtainₛ r,rr:=⟪p∈A | ∃i∈W,∃v∈W,kpair0_sat_l(p,i,v)∧∃T∈G,
    ∀y∈RR,(∃x∈RR,∃t∈RR,Rp_d(N,y,x,t)∧branch_sat_l(FF,T,t))→rd_entry0_sat_l(i,v,y)⟫ using JE
  have row i v:Rd_entry_d i v r↔∃T,E.mem T G∧EffDigitVote ZE W RR FF N T i v:=by
    constructor
    · rintro ⟨p,pair,pr⟩
      obtain ⟨_,a,aw,b,bw,ab,T,tg,hit⟩:=(rr p).mp pr
      obtain ⟨rfl,rfl⟩:=kpair_injective_l E pair ab
      exact ⟨T,tg,aw,bw,hit⟩
    · rintro ⟨T,tg,iw,vw,hit⟩
      obtain ⟨p,pair⟩:=JE.total i v
      exact ⟨p,pair,(rr p).mpr ⟨(ap p).mpr ⟨i,iw,v,vw,pair⟩,i,iw,v,vw,pair,T,tg,hit⟩⟩
  have read i v:Rd_entry_d (e.map i) (e.map v) r↔
      ∃T,E.mem (e.map T) G∧EffDigitVote Z w R F NP T i v:=by
    refine (row (e.map i) (e.map v)).trans ⟨?_,?_⟩
    · rintro ⟨T,tg,hit⟩
      obtain ⟨T0,tq,rfl⟩:=(e.full Q T).mp (gs T tg)
      exact ⟨T0,tg,(eff_digit_vote_image ZE Z e typed np).mpr hit⟩
    · rintro ⟨T,tg,hit⟩
      exact ⟨e.map T,tg,(eff_digit_vote_image ZE Z e typed np).mp hit⟩
  have nonempty i (iw:E.mem i W):∃v,E.mem v W∧Rd_entry_d i v r:=by
    obtain ⟨i0,iw0,rfl⟩:=(e.full w i).mp iw
    obtain ⟨T,v,tg,hit⟩:=eff_Q_hit_digit Z tests gen iw0
    exact ⟨e.map v,e.mem.mpr hit.2.1,(read i0 v).mpr ⟨T,tg,hit⟩⟩
  have uniq i v v' (iv:Rd_entry_d i v r)(iv':Rd_entry_d i v' r):v=v':=by
    obtain ⟨T,tg,iw,vw,_⟩:=(row i v).mp iv
    obtain ⟨U,ug,_,vw',_⟩:=(row i v').mp iv'
    obtain ⟨i0,_,rfl⟩:=(e.full w i).mp iw
    obtain ⟨v0,_,rfl⟩:=(e.full w v).mp vw
    obtain ⟨v1,_,rfl⟩:=(e.full w v').mp vw'
    obtain ⟨T0,tg0,th⟩:=(read i0 v0).mp iv
    obtain ⟨U0,ug0,uh⟩:=(read i0 v1).mp iv'
    obtain ⟨B,bg,bt,bu⟩:=gen.directed T0 U0 tg0 ug0
    obtain ⟨c,cr⟩:=ne
    obtain ⟨y,yr,hit,_⟩:=(qr B (gen.proper B bg).1).2 c cr
    exact congrArg e.map ((typed y yr).1.2 i0 v0 v1
      (th.2.2 y yr (((order B T0).mp bt).2.2 y yr hit))
      (uh.2.2 y yr (((order B U0).mp bu).2.2 y yr hit)))
  have rel:E.IsSetRelation JE r:=by
    intro p pr
    obtain ⟨i,iw,v,vw,pair⟩:=(ap p).mp ((rr p).mp pr).1
    exact ⟨i,v,pair⟩
  have fn:E.IsSetFunctionFromTo JE r W W:=by
    refine ⟨⟨rel,uniq⟩,?_,nonempty⟩
    intro i
    constructor
    · intro iw
      obtain ⟨v,vw,iv⟩:=nonempty i iw
      exact ⟨v,iv⟩
    · rintro ⟨v,iv⟩
      obtain ⟨T,tg,iw,vw,hit⟩:=(row i v).mp iv
      exact iw
  exact ⟨r,fn,read⟩

#print axioms eff_Q_literal_generic_real
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
