import ColumnZhuGoodOrderCode
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive Pmax
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "I"=>kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 2000000

/-- Initial predecessor diagrams can transfer a true rank into even a
potentially ill-founded target linear order. Only its transitivity is
needed, not well-foundedness above the marked point. -/
theorem vp_good_rank_push_trans
    {w R z f g C C' L L' b r r' a:M.Domain}
    (real:Baire_d I w R)(ze:∀t,¬M.mem t z)(zw:M.mem z w)
    (idx:Kc_index_d I w f g)
    (trans:∀x y t,M.mem x C'→M.mem y C'→M.mem t C'→
      M.PairMember I x y L'→M.PairMember I y t L'→M.PairMember I x t L')
    (h:VpGoodInitialCode Z w z f g C L b r)
    (h':VpGoodInitialCode Z w z f g C' L' b r')
    (va:M.IsWellOrderCollapseValue I L C r a):
    r=r'∧M.IsWellOrderCollapseValue I L' C' r' a:=by
  obtain ⟨_,P,Q,t,u,nt,pt,pu,pr,rel⟩:=h
  obtain ⟨hr',P',Q',t',u',nt',pt',pu',pr',rel'⟩:=h'
  have eq:=zhu_literal_hc_name_unique Z real ze zw idx nt nt'
  obtain ⟨rfl,rfl⟩:=kpair_injective_l M pt (eq.symm▸pt')
  obtain ⟨rfl,rfl⟩:=kpair_injective_l M pu pu'
  obtain ⟨D,F,pD,fD,ran⟩:=va
  obtain rfl:=pD.eq Z.1 pr
  refine ⟨rfl,_,F,pr',⟨fD.1,fD.2.1,⟨?_,?_⟩,?_⟩,ran⟩
  · exact fun x hx=>((pr' x).mp hx).1
  · intro y hy x hx xy
    obtain ⟨yc,yr⟩:=(pr' y).mp hy
    exact (pr' x).mpr ⟨hx,trans x y r hx yc hr' xy yr⟩
  · intro y hy v hv m
    rw [fD.2.2.2 y hy v hv m]
    have agree x (hx:M.mem x D) : M.PairMember I x y L↔M.PairMember I x y L' :=by
      exact ⟨fun h=>((rel' x y).mp ((rel x y).mpr ⟨hx,hy,h⟩)).2.2,
        fun h=>((rel x y).mp ((rel' x y).mpr ⟨hx,hy,h⟩)).2.2⟩
    exact ⟨fun ⟨x,hx,xy,hv⟩=>⟨x,hx,(agree x hx).mp xy,hv⟩,
       fun ⟨x,hx,xy,hv⟩=>⟨x,hx,(agree x hx).mpr xy,hv⟩⟩

#print axioms vp_good_rank_push_trans
end UltimateL.RouteCol
