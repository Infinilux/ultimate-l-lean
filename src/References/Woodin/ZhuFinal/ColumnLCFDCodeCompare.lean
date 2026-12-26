import ColumnLCFDNameBounds

namespace UltimateL.RouteLCFD
open YesMetaZFC.SetTheory Definitional.Project Internal InnerModel LargeCardinal FilterZF
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 1700000

include Z
theorem lcfd_local_code_compare {D D' V Y A A' E E' P P' H H' B B' z o m T T' α h:M.Domain}
    (sq:Oc_square_d D P B H) (sq':Oc_square_d D' P' B' H')
    (code:LcfdCode_d D V A E P H z o m T) (code':LcfdCode_d D' Y A' E' P' H' z o m T')
    (sub:M.MemberSubset D D') (aD:M.mem α D) (hD:M.mem h D)
    (za:M.mem z α) (oa:M.mem o α) (ma:M.mem m α) (zo:z≠o) (zm:z≠m) (om:o≠m)
    (first:∀i j k,M.mem i α→M.mem j α→Oc_pair_d I i j k→M.mem k h)
    (second:∀z i j k c,M.mem z α→M.mem i α→M.mem j α→Oc_pair_d I i j k→Oc_pair_d I z k c→M.mem c h)
    (agree:∀ c,M.mem c h→(M.mem c T↔M.mem c T')) :
    (∀i j,M.mem i α→M.mem j α→(LcfdEdge_d V E i j↔LcfdEdge_d Y E' i j))∧
    (∀i,M.mem i α→(LcfdInA_d A E i↔LcfdInA_d A' E' i))∧
    (∀i j,M.mem i α→M.mem j α→(LcfdMark_d D V E i j↔LcfdMark_d D' Y E' i j)) := by
  have ha:=sq.1.transitive.memberSubset aD
  have hs:=sq.1.transitive.memberSubset hD
  have pair {i j:M.Domain} (hi:M.mem i α) (hj:M.mem j α) :
      ∃k,M.mem k h∧LcfdPair_d P H i j k∧LcfdPair_d P' H' i j k := by
    obtain ⟨k,p⟩:=lcfd_pair_total sq (ha i hi) (ha j hj)
    exact ⟨k,first i j k hi hj (lcfd_pair_read Z sq p),p,lcfd_pair_between Z sq sq'
      (sub i (ha i hi)) (sub j (ha j hj)) p⟩
  have nested {tag i j:M.Domain} (hz:M.mem tag α) (hi:M.mem i α) (hj:M.mem j α) :
      ∃k c,M.mem k h∧M.mem c h∧LcfdPair_d P H i j k∧LcfdPair_d P' H' i j k∧
        LcfdPair_d P H tag k c∧LcfdPair_d P' H' tag k c := by
    obtain ⟨k,hk,p,p'⟩:=pair hi hj
    obtain ⟨c,q⟩:=lcfd_pair_total sq (ha tag hz) (hs k hk)
    exact ⟨k,c,hk,second tag i j k c hz hi hj (lcfd_pair_read Z sq p) (lcfd_pair_read Z sq q),p,p',q,
      lcfd_pair_between Z sq sq' (sub tag (ha tag hz)) (sub k (hs k hk)) q⟩
  refine ⟨?_,?_,?_⟩
  · intro i j hi hj
    obtain ⟨k,c,hk,hc,p,p',q,q'⟩:=nested za hi hj
    exact (lcfd_edge_read Z sq code zo zm (ha i hi) (ha j hj) (hs k hk) (hs c hc) p q).symm.trans
      ((agree c hc).trans (lcfd_edge_read Z sq' code' zo zm (sub i (ha i hi)) (sub j (ha j hj))
        (sub k (hs k hk)) (sub c (hs c hc)) p' q'))
  · intro i hi
    obtain ⟨c,hc,q,q'⟩:=pair oa hi
    exact (lcfd_ina_read Z sq code zo om (ha i hi) (hs c hc) q).symm.trans
      ((agree c hc).trans (lcfd_ina_read Z sq' code' zo om (sub i (ha i hi)) (sub c (hs c hc)) q'))
  · intro i j hi hj
    obtain ⟨k,c,hk,hc,p,p',q,q'⟩:=nested ma hi hj
    exact (lcfd_mark_read Z sq code zm om (ha i hi) (ha j hj) (hs k hk) (hs c hc) p q).symm.trans
      ((agree c hc).trans (lcfd_mark_read Z sq' code' zm om (sub i (ha i hi)) (sub j (ha j hj))
        (sub k (hs k hk)) (sub c (hs c hc)) p' q'))

#print axioms lcfd_local_code_compare
end UltimateL.RouteLCFD
