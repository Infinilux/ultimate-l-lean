import AvgTreeCanonical
namespace UltimateL.RouteCol.AvgTree
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2800000

-- Pack the four canonical fields as (δ,(B,(FB,T))).
set_predicate AvgPack / avgPack_m (w D Λ U Y F Kt p) in M using Z,J,Z.1 :=
  ⟪∃δ B FB T h j,AvgTreeSpec(w,D,Λ,U,Y,F,Kt,δ,B,FB,T)∧
    kpair0_sat_l(h,FB,T)∧kpair0_sat_l(j,B,h)∧kpair0_sat_l(p,δ,j)⟫

theorem avg_pack_unique {w D Λ U Y F Kt p q:M.Domain}
    (a:AvgPack Z w D Λ U Y F Kt p)(b:AvgPack Z w D Λ U Y F Kt q):p=q:=by
  obtain ⟨δ,B,FB,T,h,j,sp,hp,jp,pp⟩:=a
  obtain ⟨δ',B',FB',T',h',j',sp',hp',jp',pp'⟩:=b
  obtain ⟨rfl,rfl,rfl,rfl⟩:=avg_tree_spec_unique Z sp sp'
  have eh:=kpair_unique_l M Z.1 hp hp'
  subst h'
  have ej:=kpair_unique_l M Z.1 jp jp'
  subst j'
  exact kpair_unique_l M Z.1 pp pp'

set_predicate AvgIndexedPack / avgIndexedPack_m (w D Λ Y F UG KG i p) in M using Z,J,Z.1 :=
  ⟪∃U Kt,rd_entry0_sat_l(i,U,UG)∧rd_entry0_sat_l(i,Kt,KG)∧
    AvgPack(w,D,Λ,U,Y,F,Kt,p)⟫

/-- Collect the literal canonical averages over any actual index
set of filter and row-family graphs, by unique Replacement. -/
theorem avg_indexed_family {w D Λ Y F I UY KY UG KG:M.Domain}
    (hw:M.IsOmega w)(dc:Dc_d J w)(ord:M.IsOrdinal Λ)(ne:∃z,M.mem z Λ)
    (yp:M.IsCartesianProduct J Y w Λ)(fs:Fseq_space_d J w Y F)
    (uf:M.IsSetFunctionFromTo J UG I UY)(kf:M.IsSetFunctionFromTo J KG I KY)
    (valid:∀i U Kt,Rd_entry_d i U UG→Rd_entry_d i Kt KG→
       Maximal_d (ℳ:=M) D U∧FilterZF.Cc_d w D U∧M.IsSetFunction J Kt∧
       (∀d t,Rd_entry_d d t Kt→Tree_d F t)):
    ∃P G,M.IsSetFunctionFromTo J G I P∧
      ∀i p,Rd_entry_d i p G↔M.mem i I∧AvgIndexedPack Z w D Λ Y F UG KG i p:=by
  obtainₛ P,pr,G,gf,gr:=⟪i∈I ↦ p | AvgIndexedPack(w,D,Λ,Y,F,UG,KG,i,p)⟫ using J
  case total=>
    intro i ii
    obtain ⟨U,_,iu⟩:=uf.2.2 i ii
    obtain ⟨Kt,_,ik⟩:=kf.2.2 i ii
    obtain ⟨ultra,cc,kt,rows⟩:=valid i U Kt iu ik
    obtain ⟨δ,B,FB,T,spec,_,_,_,_,_⟩:=avg_actual_tree Z hw dc ord ne ultra cc yp fs kt rows
    obtain ⟨h,hp⟩:=J.total FB T
    obtain ⟨j,jp⟩:=J.total B h
    obtain ⟨p,pp⟩:=J.total δ j
    exact ⟨p,U,Kt,iu,ik,δ,B,FB,T,h,j,spec,hp,jp,pp⟩
  case unique=>
    intro i ii p q hp hq
    obtain ⟨U,Kt,iu,ik,pack⟩:=hp
    obtain ⟨U',Kt',iu',ik',pack'⟩:=hq
    have eu:=uf.1.2 i U' U iu' iu
    subst U'
    have ek:=kf.1.2 i Kt' Kt ik' ik
    subst Kt'
    exact avg_pack_unique Z pack pack'
  exact ⟨P,G,gf,gr⟩

#print axioms avg_pack_unique
#print axioms avg_indexed_family
end UltimateL.RouteCol.AvgTree
