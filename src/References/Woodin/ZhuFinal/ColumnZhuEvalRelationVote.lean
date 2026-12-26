import ColumnZhuEvalDiagram

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 2600000

/-- Every evaluated relation on the natural numbers has an actual old
decision table, readable by its SAME low-stage generic. This also applies
to each of the genuine counted diagrams of lower ranks and marked filters. -/
theorem zhu_eval_relation_vote
    {w χ H c R X d T δ V Q G y : M.Domain}
    (hw : M.IsOmega w) (reg : M.IsRegularCardinal I χ) (above : M.mem w χ)
    (hH : H_d I χ H) (model : Smem_d I c H R)
    (sub : Ssub_d I c d H R X T) (elem : Selem_d I w c d)
    (wX : M.mem w X) (vX : M.mem V X) (qX : M.mem Q X)
    (lim : M.IsLimitOrdinal δ) (rank : V_d I δ V) (wV : M.mem w V)
    (carrier : Ct_carrier_d I w V Q)
    (gr : ∀ a,M.mem a G↔ZhuCapturedCondition X Q a)
    (hy : ZhuEvalValue X G y) :
    ∃ F,M.mem F X ∧ ∀ i j p,M.mem i w→M.mem j w→KPair_d M p i j→
      (Rd_entry_d i j y↔∃ b,M.mem b G∧Rd_entry_d p b F) := by
  obtain ⟨a,aG,f,fX,B,BX,fn,t,ta,ht,ty⟩ := hy
  have ac := (gr a).mp aG
  obtain ⟨A,AX,au⟩ := mh_union_l CM hw reg above hH model sub elem ac.2.1
  obtain ⟨D0,F,_,FX,prod,tab⟩ := zhu_captured_digit_table CM hw reg above hH model sub elem wX qX ac.2.1 AX fX BX
  exact ⟨F,FX,fun i j p iw jw pp=>(zhu_captured_digit_read CM hw reg above hH model sub elem wX vX lim rank wV
    carrier ac.1 ac.2.1 AX fX BX au fn ta ht ty prod tab iw jw pp).trans
      (exists_congr fun b=>and_congr (gr b).symm Iff.rfl)⟩

#print axioms zhu_eval_relation_vote
end UltimateL.RouteCol
