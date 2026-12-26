import ColumnZhuGoodOrderNameCore
import YesMetaZFC.SetTheory.Ord.OrderType
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive Pmax
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K"=>ZF.modelsKP Z
local_alias "I"=>kp_pair_l K
set_option maxHeartbeats 2000000

/-- Two actual wellorders assigning the same literal predecessor
diagram assign the same actual ordinal to the marked point. -/
theorem vp_same_predecessor_rank {C C' L L' P r a a':M.Domain}
    (_wo:M.IsSetCodedWellOrder I L C)
    (wo':M.IsSetCodedWellOrder I L' C') (_hr:M.mem r C)(hr':M.mem r C')
    (pr:M.IsPredecessorSet I P L C r)
    (pr':M.IsPredecessorSet I P L' C' r)
    (agree:∀x y,M.mem x P→M.mem y P→
      (M.PairMember I x y L↔M.PairMember I x y L'))
    (va:M.IsWellOrderCollapseValue I L C r a)
    (va':M.IsWellOrderCollapseValue I L' C' r a') : a=a':=by
  obtain ⟨D,F,hD,hF,ran⟩:=va
  obtain rfl:=hD.eq Z.1 pr
  have hF':M.IsWellOrderCollapseFunction I F L' C' D:=by
    refine ⟨hF.1,hF.2.1,pr'.isInitialSegment wo' hr',?_⟩
    intro cur hc value hv m
    rw [hF.2.2.2 cur hc value hv m]
    constructor
    · rintro ⟨pre,hp,rel,ent⟩
      exact ⟨pre,hp,(agree pre cur hp hc).mp rel,ent⟩
    · rintro ⟨pre,hp,rel,ent⟩
      exact ⟨pre,hp,(agree pre cur hp hc).mpr rel,ent⟩
  obtain ⟨v,hv,uniq⟩:=ZF.wellOrderCollapseValue_existsUnique Z I wo' r hr'
  exact (uniq a ⟨D,F,pr',hF',ran⟩).trans (uniq a' va').symm

/-- A real certificate of an entire strict predecessor diagram,
with its marked next real. This names actual objects and not
merely an asserted order type. -/
def VpGoodInitialCode (w z f g C L b r:M.Domain):Prop:=
  M.mem r C∧∃P Q t u,Kh_name_d w z f g b t∧
  KPair_d M t r u∧KPair_d M u P Q∧
  M.IsPredecessorSet I P L C r∧
  (∀x y,M.PairMember I x y Q↔
     M.mem x P∧M.mem y P∧M.PairMember I x y L)

theorem vp_same_good_initial_code_rank {w R z f g C C' L L' b r r' a a':M.Domain}
    (real:Baire_d I w R)(ze:∀t,¬M.mem t z)(zw:M.mem z w)
    (idx:Kc_index_d I w f g)
    (wo:M.IsSetCodedWellOrder I L C)
    (wo':M.IsSetCodedWellOrder I L' C')
    (h:VpGoodInitialCode Z w z f g C L b r)
    (h':VpGoodInitialCode Z w z f g C' L' b r')
    (va:M.IsWellOrderCollapseValue I L C r a)
    (va':M.IsWellOrderCollapseValue I L' C' r' a') : r=r'∧a=a':=by
  obtain ⟨hr,P,Q,t,u,nt,pt,pu,pr,rel⟩:=h
  obtain ⟨hr',P',Q',t',u',nt',pt',pu',pr',rel'⟩:=h'
  have eq:=zhu_literal_hc_name_unique Z real ze zw idx nt nt'
  obtain ⟨rfl,rfl⟩:=kpair_injective_l M pt (eq.symm▸pt')
  obtain ⟨rfl,rfl⟩:=kpair_injective_l M pu pu'
  refine ⟨rfl,vp_same_predecessor_rank Z wo wo' hr hr' pr pr' ?_ va va'⟩
  intro x y hx hy
  exact ⟨fun h=>((rel' x y).mp ((rel x y).mpr ⟨hx,hy,h⟩)).2.2,
    fun h=>((rel x y).mp ((rel' x y).mpr ⟨hx,hy,h⟩)).2.2⟩
#print axioms vp_same_predecessor_rank
#print axioms vp_same_good_initial_code_rank
end UltimateL.RouteCol
