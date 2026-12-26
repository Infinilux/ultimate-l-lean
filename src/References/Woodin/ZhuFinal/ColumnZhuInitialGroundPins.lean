import ColumnZhuInitialGroundFrame
import ColumnZhuInitialSourceRead
import ColumnZhuGroundDeckCompare
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker
open UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
variable {M W Y:Structure.{0}}(Z:M.Models ZF)(ZW:W.Models ZF)(ZY:Y.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "KW" => ZF.modelsKP ZW
local_alias "KY" => ZF.modelsKP ZY
set_option maxHeartbeats 8500000
set_option maxRecDepth 6500

structure ZhuInitialGroundPins (w U:W.Domain) where
  z:W.Domain
  cert:ZhuCheckedCertDeck ZW w U z
  H:W.Domain
  h:W.Domain
  F:W.Domain
  NP:W.Domain
  idx:W.Domain
  o:W.Domain
  α:W.Domain
  β:W.Domain
  low:EffQLowPins z H h α β
  ze:∀x,¬W.mem x z

def ZhuInitialGroundPins.fields {w U:W.Domain}(p:ZhuInitialGroundPins ZW w U):Fin 14→W.Domain:=
  fun j=>[w,p.H,p.h,p.F,p.NP,p.idx,p.o,p.cert.NP,p.cert.one,p.cert.C,p.cert.F,p.cert.T,p.cert.cr,p.cert.cd].get j

include ZY in
/-- Every high fixed certificate field is decoded from the true
checked Uold in the inverse W, and every low frame field is captured
via its actual constructible stage. Only the p0 code and x/f/g
need bounded real birth. -/
theorem zhu_gtg_initial_ground_pins (i:FullMap M Y)(u:FullMap W Y)
    (iall:∀a,Y.IsOrdinal a→∃b,M.IsOrdinal b∧i.map b=a)
    (uall:∀a,Y.IsOrdinal a→∃b,W.IsOrdinal b∧u.map b=a)
    {w R z H h F idx L A NP D b C μ P O Q V k o U:M.Domain}
    {w0 U0:W.Domain}
    (we:u.map w0=i.map w)(Ue:u.map U0=i.map U)
    (eff:EffCommonAnalyticSource Z w R z H h F idx L A NP D b C μ P O Q V k)
    (ow:M.mem o w)
    (d:ZhuCheckedCertDeck Z w U z):
    ∃p:ZhuInitialGroundPins ZW w0 U0,
      (∀j:Fin 14,u.map (p.fields ZW j)=i.map ([w,H,h,F,NP,idx,o,d.NP,d.one,d.C,d.F,d.T,d.cr,d.cd].get j))∧
      u.map p.z=i.map z∧u.map p.cert.lam=i.map d.lam∧u.map p.cert.P=i.map d.P∧u.map p.cert.Q=i.map d.Q:=by
  have oz:M.IsOrdinal z:=(eff.real.1.isOrdinal K).mem eff.zw
  have oo:M.IsOrdinal o:=(eff.real.1.isOrdinal K).mem ow
  obtain ⟨z0,_,ze⟩:=uall (i.map z) ((KP.kp_ord_image_l K KY i.map i.inj i.full).mp oz)
  obtain ⟨o0,_,oe⟩:=uall (i.map o) ((KP.kp_ord_image_l K KY i.map i.inj i.full).mp oo)
  have ze0:∀x,¬W.mem x z0:=by
    intro x hx
    obtain ⟨a,az,_⟩:=(i.full z (u.map x)).mp (ze ▸ u.mem.mpr hx)
    exact eff.ze a az
  have zw0:W.mem z0 w0:=u.mem.mp (ze.symm ▸ we.symm ▸ i.mem.mpr eff.zw)
  obtain ⟨s,se,dec⟩:=zhu_ground_deck_compare Z ZW ZY i u iall uall Ue d.decode
  have sw:s 0=w0:=u.inj ((se 0).trans we.symm)
  have dec0:ZhuDeckDecode ZW U0 w0 (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 9) (s 10):=sw ▸ dec
  let dY:=zhu_checked_cert_full_image Z ZY i d iall
  have oneN:∃a,M.mem a d.one:=Classical.byContradiction fun no=>d.ne
    (Z.1.eq_of_same_members z d.one fun a=>⟨fun h=>(eff.ze a h).elim,fun h=>(no ⟨a,h⟩).elim⟩)
  obtain ⟨on,onm⟩:=oneN
  have law:ZhuBasicDeckLaw ZY (u.map w0) (u.map (s 5)) (u.map (s 6)) (u.map (s 7)) (u.map (s 8)):=by
    rw [we,se 5,se 6,se 7,se 8]
    exact ⟨dY.np,dY.tree,dY.oneMem,⟨i.map on,i.mem.mpr onm⟩⟩
  have be:ZhuBadRankPack ZY (u.map w0) (u.map (s 1)) (u.map (s 2)) (u.map (s 3)) (u.map (s 4))
      (u.map (s 7)) (u.map (s 8)) (u.map (s 8)) (u.map (s 5)) (u.map (s 6)):=by
    rw [we,se 1,se 2,se 3,se 4,se 7,se 8,se 5,se 6]
    exact dY.badEq
  have bs:ZhuBadRankPack ZY (u.map w0) (u.map (s 1)) (u.map (s 2)) (u.map (s 3)) (u.map (s 4))
      (u.map (s 7)) (u.map (s 8)) (u.map z0) (u.map (s 5)) (u.map (s 6)):=by
    rw [we,se 1,se 2,se 3,se 4,se 7,se 8,ze,se 5,se 6]
    exact dY.badStrict
  obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10⟩:=zhu_checked_cert_down ZW ZY u dec0 law ze0 zw0 be bs
  obtain ⟨α,β,pins⟩:=eff_Q_low_pins_exists (eff_Q_low_base_source Z eff eff.zw)
  have pinY:EffQLowPins (u.map z0) (i.map H) (i.map h) (i.map α) (i.map β):=
    ze.symm ▸ eff_Q_low_pins_image Z ZY i pins
  obtain ⟨H0,h0,α0,β0,He,he,ae,be',low⟩:=zhu_low_pins_full_capture ZW ZY u uall pinY
  obtain ⟨F0,_,Fe⟩:=(u.full H0 (i.map F)).mp (He.symm ▸ i.mem.mpr eff.base.fh)
  obtain ⟨NP0,_,NPe⟩:=(u.full H0 (i.map NP)).mp (He.symm ▸ i.mem.mpr eff.nh)
  obtain ⟨idx0,_,ie⟩:=(u.full H0 (i.map idx)).mp (He.symm ▸ i.mem.mpr eff.base.eh)
  let p:ZhuInitialGroundPins ZW w0 U0:=⟨z0,d0,H0,h0,F0,NP0,idx0,o0,α0,β0,low,ze0⟩
  refine ⟨p,fun j=>?_,ze,(congrArg u.map d1).trans (se 1),(congrArg u.map d2).trans (se 2),(congrArg u.map d3).trans (se 3)⟩
  have cases:j=0∨j=1∨j=2∨j=3∨j=4∨j=5∨j=6∨j=7∨j=8∨j=9∨j=10∨j=11∨j=12∨j=13:=by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact we
  · exact He
  · exact he
  · exact Fe
  · exact NPe
  · exact ie
  · exact oe
  · exact (congrArg u.map d7).trans (se 7)
  · exact (congrArg u.map d8).trans (se 8)
  · exact (congrArg u.map d4).trans (se 4)
  · exact (congrArg u.map d5).trans (se 5)
  · exact (congrArg u.map d6).trans (se 6)
  · exact (congrArg u.map d9).trans (se 9)
  · exact (congrArg u.map d10).trans (se 10)

#print axioms zhu_gtg_initial_ground_pins
end UltimateL.RouteCol
