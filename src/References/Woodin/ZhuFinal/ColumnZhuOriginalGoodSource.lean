import ColumnZhuRelativeGoodCoverage
import ColumnZhuRegularMaximalSource
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.HODSeat.UBScaleSource UltimateL.RouteOrdGame
variable {M:Structure.{0}}(Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 7000000

/-- One genuine high-case certificate source, on the original real
carrier, including the exact cone of local initial-ordinal coverage. -/
structure ZhuOriginalGoodData (w R θ z:M.Domain) where
  delta : M.Domain
  kappa : M.Domain
  S : M.Domain
  S' : M.Domain
  cone : M.Domain
  NP : M.Domain
  one : M.Domain
  P : M.Domain
  Q : M.Domain
  C : M.Domain
  F : M.Domain
  T : M.Domain
  cr : M.Domain
  cd : M.Domain
  clock : M.mem delta θ
  regular : M.IsRegularCardinal J delta
  small : M.mem kappa θ
  support : M.MemberSubset S delta
  ordS' : ∀a,M.mem a S'→M.IsOrdinal a
  maxS' : ∀P,(∀a,M.mem a P→M.IsOrdinal a)→∃d,M.mem d R∧∀x,M.mem x R→
    RelLe (M:=M) z d x→RelativeIncl (M:=M) R P S' x
  coneReal : M.mem cone R
  sameCone : ∀y,M.mem y R→RelLe (M:=M) z cone y→∀r,M.mem r R→(RelLe S' r y↔RelLe S r y)
  oneMem : M.mem one w
  oneNe : z≠one
  np : Npair_d J w NP
  frame : ZhuGlobalCertFrame Z w kappa P Q C cr cd
  words : Fseq_space_d J w C F
  tree : Tree_d F T
  source : ZhuGoodOrderSource Z w R S NP one C F T cr cd
  allrank : ∀y r d,ZhuGlobalCertAt Z w C F T cr cd y r d→∃a,ZhuDiagramRank Z w NP one d a
  badEq : ∀y r s a,ZhuGlobalCertRank Z w NP one C F T cr cd y r a→
    ZhuGlobalCertRank Z w NP one C F T cr cd y s a→r=s
  badStrict : ∀y r a b,ZhuGlobalCertRank Z w NP one C F T cr cd y r a→
    ZhuGlobalCertRank Z w NP one C F T cr cd y r b→a=b
  pins : ∀y U, M.mem y R→Seed (M:=M) S' y U→
    La_d U S∧La_d U w∧La_d U kappa∧La_d U P∧La_d U Q∧La_d U C∧
      La_d U F∧La_d U T∧La_d U NP∧La_d U one∧La_d U cr∧La_d U cd
  coverage : ∀y U,M.mem y R→RelLe (M:=M) z cone y→∀seed:Seed (M:=M) S' y U,
    ∃s:Fin 9→(relativeModel Z U).Domain,
      (∀i,(s i).val=([w,NP,one,C,F,T,cr,cd,y]:List M.Domain).get i)∧
      ZhuOrderCoverage (la_model_zf_l U Z seed.transitive) (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8)

variable {E:Structure.{0}}(ZE:E.Models ZF)(e:FullMap M E)
local_alias "JE" => kp_pair_l (ZF.modelsKP ZE)

include Z ZE in
theorem zhu_actual_original_good_source (inner:Im_d e.map)
    {w R θ z f g B A₀ T₀:M.Domain}
    (real:Baire_d J w R) (ad:AD_d J) (dc:Dc_d J w) (th:Theta J R θ)
    (sub0:M.MemberSubset A₀ R) (seed:Seed (M:=M) A₀ R T₀) (all:∀x,La_d T₀ x)
    (card:M.IsCardinal J θ) (wθ:M.mem w θ)
    (det:∀η,M.mem η θ→OrdinalPullbackDetAt Z w η R)
    (ze:∀u,¬M.mem u z) (zw:M.mem z w) (idx:Kc_index_d J w f g)
    (upper:Baire_d JE (e.map w) (e.map R)) (ad':AD_d JE)
    (br:M.MemberSubset B R) (bad:¬GhTwoSuslin Z w R B)
    {Λ Y F T:E.Domain} (oΛ:E.IsOrdinal Λ) (pair:E.IsCartesianProduct JE Y (e.map w) Λ)
    (fs:Fseq_space_d JE (e.map w) Y F) (tree:Tree_d F T)
    (read:∀x,E.mem x (e.map R)→(Tp_projection_d JE (e.map w) (e.map w) Y F T x↔E.mem x (e.map B))):
    Nonempty (ZhuOriginalGoodData Z w R θ z):=by
  obtain ⟨δ,A,κ,S,dt,lim,reg,wδ,_spec,nonmax,_ar,_exit,κθ,κc,_pos,_min,cover,sd,max,_pay⟩:=
    vp_actual_regular_maximal_source ZE Z e inner real ad dc th sub0 seed all card wθ det ze zw idx upper ad' br bad oΛ pair fs tree read
  have co B (bs:M.MemberSubset B R)(ex:∃γ,M.IsOrdinal γ∧GhOrdinaryProjection Z w γ B):GhOrdinaryProjection Z w κ B:=
    (cover B bs ex).2
  obtain ⟨NP,one,P,Q,C,F,T,cr,cd,np,ow,ne,frame,words,tree,_,src⟩:=
    zhu_good_nested_source Z real ad dc th sub0 seed all ze ze zw idx det wδ dt reg sd nonmax κc co
  have source:ZhuGoodOrderSource Z w R S NP one C F T cr cd:=src
  have ordS:∀a,M.mem a S→M.IsOrdinal a:=fun a as=>lim.1.1.mem (sd a as)
  obtain ⟨S',c,K',so,crR,_,pin,cone,max'⟩:=zhu_augmented_cert_source Z real ordS max κc.1.1
    frame.pairP frame.pairQ frame.pairC words tree np ow
  obtain ⟨allrank,badEq,badStrict,_down⟩:=zhu_good_order_properties Z real source
  refine ⟨⟨δ,κ,S,S',c,NP,one,P,Q,C,F,T,cr,cd,dt,reg,κθ,sd,so,max',crR,cone,ow,ne,np,
    frame,words,tree,source,allrank,badEq,badStrict,?_,?_⟩⟩
  · intro y U yr su
    obtain ⟨sh,wh,lh,ph,qh,ch,fh,th,nph,oh⟩:=pin y U su
    let N:=relativeModel Z U
    let W:=la_model_zf_l U Z su.transitive
    let j:=la_inner_l Z su.transitive
    let j₀:FullMap N M:=⟨Subtype.val,j.inj,j.full⟩
    let w₀:N.Domain:=⟨w,wh⟩
    let κ₀:N.Domain:=⟨κ,lh⟩
    let P₀:N.Domain:=⟨P,ph⟩
    let Q₀:N.Domain:=⟨Q,qh⟩
    let C₀:N.Domain:=⟨C,ch⟩
    let F₀:N.Domain:=⟨F,fh⟩
    let T₀:N.Domain:=⟨T,th⟩
    have hw:N.IsOmega w₀:=la_omega_l U Z su.transitive real.1
    obtain ⟨r₀,d₀,er,ed,_,_,_⟩:=zhu_lower_cert_frame W Z j₀ (Λ:=κ₀) (P:=P₀) (Q:=Q₀) (C:=C₀)
      (F:=F₀) (T:=T₀) hw frame words tree
    exact ⟨sh,wh,lh,ph,qh,ch,fh,th,nph,oh,er ▸ r₀.property,ed ▸ d₀.property⟩
  · intro y U yr cy su
    exact zhu_relative_good_coverage Z real yr so su source frame words tree (cone y yr cy) (pin y U su).2

#print axioms zhu_actual_original_good_source
end UltimateL.RouteCol
