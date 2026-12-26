import ColumnZhuPointwiseNames
import ColumnZhuGlobalCertFrame
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.TreeProjectionTransfer
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Sealing UltimateL.Sealing.Measure
variable {M:Structure.{0}}(Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 4500000

set_predicate ZhuNestedEncode / zhuNestedEncode_m (NP v u) in M using J :=
  ⟪∃a b c l q p i j,kpair0_sat_l(v,a,q)∧kpair0_sat_l(q,b,p)∧kpair0_sat_l(p,c,l)∧
    Np_d(NP,b,c,j)∧Np_d(NP,a,j,i)∧kpair0_sat_l(u,i,l)⟫

include Z in
/-- Pointwise nested arithmetic triple and original ordinal label are
in literal bijection with the ordinary ω×Λ alphabet. -/
theorem zhu_nested_encode {w Λ P Q C cr cd Y NP:M.Domain}
    (cf:ZhuGlobalCertFrame Z w Λ P Q C cr cd)(yp:M.IsCartesianProduct J Y w Λ)
    (np:Npair_d J w NP):
    ∃e,M.IsSetBijectionFromTo J e C Y∧
      ∀v u,Rd_entry_d v u e↔M.mem v C∧ZhuNestedEncode Z NP v u:=by
  obtainₛ (point) e,ef,er:=⟪v∈C ↦ u∈Y | ZhuNestedEncode(NP,v,u)⟫ using J
  case value =>
    intro v vc
    obtain ⟨a,aw,q,qQ,vq⟩:=(cf.pairC v).mp vc
    obtain ⟨b,bw,p,pP,qp⟩:=(cf.pairQ q).mp qQ
    obtain ⟨c,cw,l,ll,pl⟩:=(cf.pairP p).mp pP
    obtain ⟨j,jw,bj⟩:=np_total_l J np bw cw
    obtain ⟨i,iw,ai⟩:=np_total_l J np aw jw
    obtain ⟨u,ui⟩:=J.total i l
    refine ⟨u,(yp u).mpr ⟨i,iw,l,ll,ui⟩,⟨a,b,c,l,q,p,i,j,vq,qp,pl,bj,ai,ui⟩,?_⟩
    rintro u' ⟨a',b',c',l',q',p',i',j',vq',qp',pl',bj',ai',ui'⟩
    obtain ⟨rfl,rfl⟩:=kpair_injective_l M vq vq'
    obtain ⟨rfl,rfl⟩:=kpair_injective_l M qp qp'
    obtain ⟨rfl,rfl⟩:=kpair_injective_l M pl pl'
    obtain rfl:=np_unique_l J np bj bj'
    obtain rfl:=np_unique_l J np ai ai'
    exact kpair_unique_l M Z.1 ui ui'
  have inj:M.IsSetInjectionFromTo J e C Y:=by
    refine ⟨ef,?_⟩
    intro v v' u vu v'u
    obtain ⟨_,a,b,c,l,q,p,i,j,vq,qp,pl,bj,ai,ui⟩:=(er v u).mp vu
    obtain ⟨_,a',b',c',l',q',p',i',j',vq',qp',pl',bj',ai',ui'⟩:=(er v' u).mp v'u
    obtain ⟨rfl,rfl⟩:=kpair_injective_l M ui ui'
    obtain ⟨rfl,rfl⟩:=np_injective_l J np ai ai'
    obtain ⟨rfl,rfl⟩:=np_injective_l J np bj bj'
    obtain rfl:=kpair_unique_l M Z.1 pl pl'
    obtain rfl:=kpair_unique_l M Z.1 qp qp'
    exact kpair_unique_l M Z.1 vq vq'
  refine ⟨e,⟨inj,?_⟩,er⟩
  intro u uy
  obtain ⟨i,iw,l,ll,ui⟩:=(yp u).mp uy
  obtain ⟨a,j,aw,jw,ai⟩:=np_surj_l J np iw
  obtain ⟨b,c,bw,cw,bj⟩:=np_surj_l J np jw
  obtain ⟨p,pl⟩:=J.total c l
  obtain ⟨q,qp⟩:=J.total b p
  obtain ⟨v,vq⟩:=J.total a q
  have vp:=(cf.pairP p).mpr ⟨c,cw,l,ll,pl⟩
  have vq':=(cf.pairQ q).mpr ⟨b,bw,p,vp,qp⟩
  have vc:=(cf.pairC v).mpr ⟨a,aw,q,vq',vq⟩
  exact ⟨v,vc,(er v u).mpr ⟨vc,a,b,c,l,q,p,i,j,vq,qp,pl,bj,ai,ui⟩⟩

#print axioms zhu_nested_encode
end UltimateL.RouteCol
