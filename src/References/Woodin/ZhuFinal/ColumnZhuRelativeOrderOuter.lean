import ColumnZhuActualClassOrder
import ColumnZhuOrderInitialOuter
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro UltimateL.Intro.RankMarker
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
variable {M:Structure.{0}}(Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 6500000

include Z in
/-- The transferred finite order formula inside an actual relative
model gives ambient rank coverage of ALL its real members, and the
entire initial segment of ANY ambient certified rank. The latter
uses actual bounded-rank BAD descent, not absoluteness of all branches. -/
theorem zhu_relative_order_outer (d:ZhuJointCertDeck M Z)
    {U L R z:M.Domain}(seed:Seed (M:=M) U d.y L)
    (pins:La_d L d.lam∧La_d L d.P∧La_d L d.Q)
    (s:Fin 9→(relativeModel Z L).Domain)
    (sr:∀i,(s i).val=([d.w,d.NP,d.one,d.C,d.F,d.T,d.rmap,d.dmap,d.y].get i))
    (coverage:ZhuOrderCoverage (la_model_zf_l L Z seed.transitive)
      (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8))
    (real:Baire_d J d.w R)(dc:Dc_d J d.w)(zw:M.mem z d.w)(ne:z≠d.one)
    (badEq:ZhuBadRankPack Z d.w d.lam d.P d.Q d.C d.NP d.one d.one d.F d.T)
    (badStrict:ZhuBadRankPack Z d.w d.lam d.P d.Q d.C d.NP d.one z d.F d.T):
    (∀b,La_d L b→Fn0_d d.w d.w b→∃α,ZhuJointCertDeck.Hit Z d b α)∧
    (∀r a,ZhuJointCertDeck.Hit Z d r a→∀b,M.mem b a→∃v,ZhuJointCertDeck.Hit Z d v b):=by
  let N:=relativeModel Z L
  let V:=la_model_zf_l L Z seed.transitive
  let I:=kp_pair_l (ZF.modelsKP V)
  let e:FullMap N M:=⟨Subtype.val,(la_inner_l Z seed.transitive).inj,(la_inner_l Z seed.transitive).full⟩
  let Λ:N.Domain:=⟨d.lam,pins.1⟩
  let P:N.Domain:=⟨d.P,pins.2.1⟩
  let Q:N.Domain:=⟨d.Q,pins.2.2⟩
  have e0:e.map (s 0)=d.w:=sr 0
  have e1:e.map (s 1)=d.NP:=sr 1
  have e2:e.map (s 2)=d.one:=sr 2
  have e3:e.map (s 3)=d.C:=sr 3
  have e4:e.map (s 4)=d.F:=sr 4
  have e5:e.map (s 5)=d.T:=sr 5
  have e6:e.map (s 6)=d.rmap:=sr 6
  have e7:e.map (s 7)=d.dmap:=sr 7
  have e8:e.map (s 8)=d.y:=sr 8
  have hw:N.IsOmega (s 0):=la_omega_l L Z seed.transitive ((sr 0).symm▸d.hw)
  have ol:N.IsOrdinal Λ:=(KP.kp_ord_image_l (ZF.modelsKP V) K e.map e.inj e.full).mpr d.ol
  have cfE:ZhuGlobalCertFrame Z (e.map (s 0)) (e.map Λ) (e.map P) (e.map Q) (e.map (s 3)) d.rmap d.dmap:=by
    rw [e0,e3];exact d.frame
  have fsE:Fseq_space_d J (e.map (s 0)) (e.map (s 3)) (e.map (s 4)):=by rw [e0,e3,e4];exact d.words
  have trE:Tree_d (e.map (s 4)) (e.map (s 5)):=by rw [e4,e5];exact d.tree
  obtain ⟨cr,cd,rc,rd,cf,fs,tr⟩:=zhu_lower_cert_frame V Z e hw cfE fsE trE
  have eqc:cr=s 6:=e.inj (rc.trans e6.symm)
  have eqd:cd=s 7:=e.inj (rd.trans e7.symm)
  subst cr;subst cd
  have np:Npair_d I (s 0) (s 1):=vp_npair_reflect V Z e (e0.symm▸e1.symm▸d.np)
  have yf:N.IsSetFunctionFromTo I (s 8) (s 0) (s 0):=function_down Z V e (e0.symm▸e8.symm▸d.yf)
  let q:ZhuJointCertDeck N V:=⟨s 0,Λ,P,Q,s 3,s 6,s 7,s 4,s 5,s 1,s 2,s 8,hw,ol,np,cf,fs,tr,yf⟩
  have all:∀a,M.IsOrdinal a→∃a₀,N.IsOrdinal a₀∧e.map a₀=a:=by
    intro a oa
    let a₀:N.Domain:=⟨a,la_ordinal_l L (ZF.models_kpi_l Z) seed.transitive oa⟩
    exact ⟨a₀,(KP.kp_ord_image_l (ZF.modelsKP V) K e.map e.inj e.full).mpr oa,rfl⟩
  constructor
  · intro b bL bf
    let b₀:N.Domain:=⟨b,bL⟩
    have bf₀:Fn0_d (s 0) (s 0) b₀:=(rq_fn_image_l V Z e.map e.inj e.full (s 0) (s 0) b₀).mpr (e0.symm▸bf)
    obtain ⟨α,hit⟩:=coverage.1 b₀ bf₀
    have img:=zhu_global_cert_rank_image V Z e cf hit
    refine ⟨α.val,?_⟩
    unfold ZhuJointCertDeck.Hit
    rw [e0,e1,e2,e3,e4,e5,e6,e7,e8] at img
    exact img
  · have real':Baire_d J (e.map q.w) R:=e0.symm▸real
    have eq':ZhuBadRankPack Z (e.map q.w) (e.map q.lam) (e.map q.P) (e.map q.Q) (e.map q.C)
        (e.map q.NP) (e.map q.one) (e.map q.one) (e.map q.F) (e.map q.T):=
      e0.symm▸e1.symm▸e2.symm▸e3.symm▸e4.symm▸e5.symm▸badEq
    have st':ZhuBadRankPack Z (e.map q.w) (e.map q.lam) (e.map q.P) (e.map q.Q) (e.map q.C)
        (e.map q.NP) (e.map q.one) z (e.map q.F) (e.map q.T):=
      e0.symm▸e1.symm▸e2.symm▸e3.symm▸e4.symm▸e5.symm▸badStrict
    have h:=zhu_order_initial_outer V Z e q all coverage real' (e0.symm▸dc) (e0.symm▸zw) (e2.symm▸ne) eq' st'
    unfold ZhuJointCertDeck.Hit
    simpa only [q,e0,e1,e2,e3,e4,e5,e6,e7,e8] using h

#print axioms zhu_relative_order_outer
end UltimateL.RouteCol
