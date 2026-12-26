import ColumnZhuBadLetterMaps
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker
variable {M:Structure.{0}}(Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 3500000

set_predicate ZhuGlobalCertR / zhuGlobalCertR_m (v r) in M :=
  ⟪∃y q p,kpair0_sat_l(v,y,q)∧kpair0_sat_l(q,r,p)⟫
set_predicate ZhuGlobalCertD / zhuGlobalCertD_m (v d) in M :=
  ⟪∃y q r p l,kpair0_sat_l(v,y,q)∧kpair0_sat_l(q,r,p)∧kpair0_sat_l(p,d,l)⟫

structure ZhuGlobalCertFrame (w Λ P Q C rmap dmap:M.Domain):Prop where
  pairP:M.IsCartesianProduct J P w Λ
  pairQ:M.IsCartesianProduct J Q w P
  pairC:M.IsCartesianProduct J C w Q
  rFn:M.IsSetFunctionFromTo J rmap C w
  dFn:M.IsSetFunctionFromTo J dmap C w
  rRead:∀v r,Rd_entry_d v r rmap↔M.mem v C∧ZhuGlobalCertR v r
  dRead:∀v d,Rd_entry_d v d dmap↔M.mem v C∧ZhuGlobalCertD v d

include Z in
theorem zhu_global_cert_frame {w Λ P Q C:M.Domain}
    (pp:M.IsCartesianProduct J P w Λ)(qp:M.IsCartesianProduct J Q w P)(cp:M.IsCartesianProduct J C w Q):
    ∃rmap dmap,ZhuGlobalCertFrame Z w Λ P Q C rmap dmap:=by
  obtainₛ (point) rmap,rf,rr:=⟪v∈C ↦ r∈w | ZhuGlobalCertR(v,r)⟫ using J
  case value =>
    intro v vc
    obtain ⟨y,yw,q,qQ,vq⟩:=(cp v).mp vc
    obtain ⟨r,rw,p,pP,qp'⟩:=(qp q).mp qQ
    refine ⟨r,rw,⟨y,q,p,vq,qp'⟩,?_⟩
    rintro r' ⟨y',q',p',vq',qp''⟩
    obtain ⟨rfl,rfl⟩:=kpair_injective_l M vq vq'
    exact (kpair_injective_l M qp' qp'').1
  obtainₛ (point) dmap,df,dr:=⟪v∈C ↦ d∈w | ZhuGlobalCertD(v,d)⟫ using J
  case value =>
    intro v vc
    obtain ⟨y,yw,q,qQ,vq⟩:=(cp v).mp vc
    obtain ⟨r,rw,p,pP,qp'⟩:=(qp q).mp qQ
    obtain ⟨d,dw,l,lΛ,dl⟩:=(pp p).mp pP
    refine ⟨d,dw,⟨y,q,r,p,l,vq,qp',dl⟩,?_⟩
    rintro d' ⟨y',q',r',p',l',vq',qp'',dl'⟩
    obtain ⟨rfl,rfl⟩:=kpair_injective_l M vq vq'
    obtain ⟨rfl,rfl⟩:=kpair_injective_l M qp' qp''
    exact (kpair_injective_l M dl dl').1
  exact ⟨rmap,dmap,pp,qp,cp,rf,df,rr,dr⟩

set_predicate ZhuGlobalCertAt / zhuGlobalCertAt_m (w C F T rmap dmap y r d) in M using Z,J,Z.1 :=
  ⟪∃b,Formula.satisfies_isFunctionFromTo_iff(b,w,C)∧Branch_d(F,T,b)∧
      Formula.satisfies_isLeftFunctionProjection_iff(y,b,w,w)∧
      Formula.satisfies_isFunctionFromTo_iff(r,w,w)∧Formula.satisfies_isFunctionFromTo_iff(d,w,w)∧
      Fseq_recode_d(rmap,b,r)∧Fseq_recode_d(dmap,b,d)⟫

set_predicate ZhuGlobalCertRank / zhuGlobalCertRank_m (w NP one C F T rmap dmap y r a) in M using Z,J,Z.1 :=
  ⟪∃d,ZhuGlobalCertAt(w,C,F,T,rmap,dmap,y,r,d)∧ZhuDiagramRank(w,NP,one,d,a)⟫

#print axioms zhu_global_cert_frame
end UltimateL.RouteCol
