import ColumnZhuGoodOrderRank
import UltimateL_SteelForcingLift
import UltimateL_WoodinGHOrdinalTreeTrace
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive Pmax
open UltimateL.Sealing.Measure UltimateL.Sealing LargeCardinal Stationary
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "I"=>kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 2000000

/-- A genuine recoding by the graph of an injective label map, whose
finite words are all contained in a second tree, transports every actual
positive projection. No equality of the full tree image is asserted. -/
theorem vp_good_tree_projection_push
    {w a a' Q Q' F F' T T' j:M.Domain}
    (hw:M.IsOmega w)
    (p:M.IsCartesianProduct I Q w a)
    (p':M.IsCartesianProduct I Q' w a')
    (ji:M.IsSetInjectionFromTo I j a a')
    (fs:Fseq_space_d I w Q F)
    (fs':Fseq_space_d I w Q' F')
    (tr:Tree_d F T)
    (nodes:∀e,CoordInj Z w a a' Q Q' j e→
      ∀r s,M.mem r T→M.mem s F'→Fseq_recode_d I e r s→M.mem s T')
    {x:M.Domain} (hit:Tp_projection_d I w w Q F T x):
    Tp_projection_d I w w Q' F' T' x:=by
  obtain ⟨e,he⟩:=exists_coord_inj Z p p' ji
  obtain ⟨T₁,_,read,hits⟩:=recode_tree_of_inj Z hw he fs fs' tr
  obtain ⟨q,fq,br,px⟩:=(hits x).mpr hit
  refine ⟨q,fq,?_,px⟩
  apply (tree_branch_l I Z hw fs' fq).mpr
  intro n hn
  obtain ⟨r,hr,cut⟩:=(tree_branch_l I Z hw fs' fq).mp br n hn
  obtain ⟨rf,s,hs,rec⟩:=(read r).mp hr
  exact ⟨r,nodes e he s r hs rf rec,cut⟩

/-- The fixed section of a good-order certificate tree is read on one
literal tuple of REALS. If all old certificate projections survive in
the moved tree, the two actual wellorders agree at every marked point
for which an old certificate exists. -/
theorem vp_good_initial_rank_push
    {w R z f g C C' L L' r a:M.Domain}
    (real:Baire_d I w R)(ze:∀t,¬M.mem t z)(zw:M.mem z w)
    (idx:Kc_index_d I w f g)
    (wo:M.IsSetCodedWellOrder I L C)
    (wo':M.IsSetCodedWellOrder I L' C')
    (va:M.IsWellOrderCollapseValue I L C r a)
    (cert:∃b,M.mem b R∧VpGoodInitialCode Z w z f g C L b r)
    (push:∀b,M.mem b R→(∃t,VpGoodInitialCode Z w z f g C L b t)→
                          ∃t,VpGoodInitialCode Z w z f g C' L' b t):
    M.mem r C'∧M.IsWellOrderCollapseValue I L' C' r a:=by
  obtain ⟨b,hb,h⟩:=cert
  obtain ⟨t,ht⟩:=push b hb ⟨r,h⟩
  obtain ⟨a',v',_⟩:=ZF.wellOrderCollapseValue_existsUnique Z I wo' t ht.1
  obtain ⟨same,rank⟩:=vp_same_good_initial_code_rank Z real ze zw idx wo wo' h ht va v'
  cases same
  cases rank
  exact ⟨ht.1,v'⟩

#print axioms vp_good_tree_projection_push
#print axioms vp_good_initial_rank_push
end UltimateL.RouteCol
