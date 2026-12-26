import ColumnZhuGoodPackedSource
import ColumnZhuNestedTree
import ColumnZhuAugmentedCertSource
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.RouteUniform
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.HODSeat.UBScaleSource UltimateL.RouteOrdGame
variable {M:Structure.{0}}(Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 6000000

/-- True source relation in original N: each real in the canonical
relative model has an actual full predecessor certificate and every
positive certificate names its exact genuine ordinal index. -/
theorem zhu_good_nested_source {w R θ A₀ T₀ δ κ A z f g o:M.Domain}
    (real:Baire_d J w R)(ad:AD_d J)(dc:Dc_d J w)(th:Theta J R θ)
    (sub0:M.MemberSubset A₀ R)(seed:Seed (M:=M) A₀ R T₀)
    (all:∀x,La_d T₀ x)(empty:∀x,¬M.mem x o)(ze:∀x,¬M.mem x z)(zw:M.mem z w)
    (idx:Kc_index_d J w f g)
    (det:∀γ,M.mem γ θ→OrdinalPullbackDetAt Z w γ R)
    (wk:M.mem w δ)(dt:M.mem δ θ)(reg:M.IsRegularCardinal J δ)(sub:M.MemberSubset A δ)
    (nonmax:∀α Q,M.mem α δ→M.MemberSubset Q α→∃P,
      (∀a,M.mem a P→M.IsOrdinal a)∧∀x,M.mem x R→¬RelativeIncl (M:=M) R P Q x)
    (card:M.IsInfiniteCardinal J w κ)
    (cover:∀B,M.MemberSubset B R→(∃γ,M.IsOrdinal γ∧GhOrdinaryProjection Z w γ B)→GhOrdinaryProjection Z w κ B):
    ∃NP one P Q C F T cr cd, Npair_d J w NP∧M.mem one w∧z≠one∧
      ZhuGlobalCertFrame Z w κ P Q C cr cd∧ Fseq_space_d J w C F∧ Tree_d F T∧
      (∀y r d,M.mem y R→M.mem r R→M.mem d R→
        (ZhuGlobalCertAt Z w C F T cr cd y r d↔ZhuGoodArithmetic Z w R A z f g one y r d))∧
      (∀y U,M.mem y R→Seed (M:=M) A y U→
        ∃V L,M.IsSetCodedWellOrder J L V∧
          (∀r,M.mem r V↔M.mem r R∧La_d U r)∧
          (∀r,M.mem r V→∃a,ZhuGlobalCertRank Z w NP one C F T cr cd y r a)∧
          (∀r d,M.mem r R→M.mem d R→ZhuGlobalCertAt Z w C F T cr cd y r d→
            M.mem r V∧∃a,M.IsWellOrderCollapseValue J L V r a∧ZhuDiagramRank Z w NP one d a)):=by
  obtain ⟨NP,one,V,nop,np,nr,ow,ne,vs,⟨Y,W,T₀',yp,ws,tree,proj⟩,read⟩:=
    zhu_good_packed_source Z real ad dc th sub0 seed all empty ze zw idx det wk dt reg sub nonmax card cover
  obtainₛ P,pp:=⟪w×κ⟫ using J
  obtainₛ Q,qp:=⟪w×P⟫ using J
  obtainₛ C,cp:=⟪w×Q⟫ using J
  obtain ⟨cr,cd,frame⟩:=zhu_global_cert_frame Z pp qp cp
  obtain ⟨e,F,T,eb,fs,tr,eq⟩:=zhu_nested_tree_equiv Z real.1 frame yp np ws tree
  have law y r d (yr:M.mem y R)(rr:M.mem r R)(dr:M.mem d R):
      ZhuGlobalCertAt Z w C F T cr cd y r d↔ZhuGoodArithmetic Z w R A z f g one y r d:=by
    have yf:=(real.2 y).mp yr
    have rf:=(real.2 r).mp rr
    have df:=(real.2 d).mp dr
    obtain ⟨s,sf,inner⟩:=rp_exists_l J Z np rf df
    obtain ⟨t,tf,outer⟩:=rp_exists_l J Z np yf sf
    exact (eq y r d s t yf rf df sf tf inner outer).trans
      ((proj t (fn0_of_function_l K tf)).trans (read t y r d s ((real.2 t).mpr tf) yr rr dr
        ((real.2 s).mpr sf) outer inner))
  refine ⟨NP,one,P,Q,C,F,T,cr,cd,np,ow,ne,frame,fs,tr,law,?_⟩
  intro y U yr su
  obtain ⟨V,L,wo,count,vr,rel⟩:=zhu_support_order Z real ad dc wk reg sub yr su
  refine ⟨V,L,wo,vr,?_,?_⟩
  · intro r rv
    have rr:=((vr r).mp rv).1
    obtain ⟨d,dr,good⟩:=zhu_good_arithmetic_exists Z real ze zw idx ow ne su count vr rel rv
    obtain ⟨_,a,_,rank⟩:=zhu_good_arithmetic_rank Z real ze zw idx np nr su wo vr rel good
    exact ⟨a,d,(law y r d yr rr dr).mpr good,rank⟩
  · intro r d rr dr hit
    exact zhu_good_arithmetic_rank Z real ze zw idx np nr su wo vr rel ((law y r d yr rr dr).mp hit)

#print axioms zhu_good_nested_source
end UltimateL.RouteCol
