import ColumnZhuDigitRead

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 2600000

include CM in
theorem zhu_stage_hit_set (X Q : M.Domain) :
    ∃ G,∀ a,M.mem a G↔ZhuCapturedCondition X Q a := by
  obtainₛ G,gr := ⟪a ∈ X | a ∈ Q ∧ ∃ t ∈ a,ch_hit_sat_l(a,X,t)⟫
  exact ⟨G,fun a=>(gr a).trans ⟨fun ⟨ax,aq,h⟩=>⟨aq,ax,h⟩,fun ⟨aq,ax,h⟩=>⟨ax,aq,h⟩⟩⟩

set_predicate ZhuIdentityGraph / zhu_identity_graph_m (a f) in M satisfies zhu_identity_graph_read :=
  ⟪fn0_sat_l(a,a,f) ∧ ∀ s ∈ a,rd_entry0_sat_l(s,s,f)⟫

theorem zhu_identity_graph_delta {n} (a f : Term n) : (zhu_identity_graph_m a f).IsDelta0 :=
  .conj (fn0_delta_l ..) (.forallMem _ (rd_entry0_delta_l ..))

/-- The actual evaluation model contains the literal trace of the capture
hull on any lower rank carrier that is below its own Woodin stage. This
is the genuine old-set-counting representative, not an assumed external
cover or a generic in the original ground. -/
theorem zhu_eval_trace
    {w χ H c R X d T δ V Q G A : M.Domain}
    (hw : M.IsOmega w) (reg : M.IsRegularCardinal I χ) (above : M.mem w χ)
    (hH : H_d I χ H) (model : Smem_d I c H R)
    (sub : Ssub_d I c d H R X T) (elem : Selem_d I w c d)
    (count : M.CardinalLessOrEqual I X w) (wX : M.mem w X) (vX : M.mem V X)
    (lim : M.IsLimitOrdinal δ) (rank : V_d I δ V) (wV : M.mem w V)
    (carrier : Ct_carrier_d I w V Q)
    (gr : ∀ a,M.mem a G↔ZhuCapturedCondition X Q a)
    (AX : M.mem A X) (AV : M.mem A V) :
    ∃ t,ZhuEvalValue X G t∧Sp_inter_d A X t := by
  obtain ⟨S,a,SX,aX,aV,space,dom⟩ := zhu_captured_point_space CM hw
    (ZF.h_transitive_l I Z hH) model sub elem wX AX vX lim rank wV AV
  obtain ⟨t,tr⟩ := sp_inter_exists_l (ZF.modelsKP Z) A X
  obtain ⟨k,ki⟩ := count
  obtain ⟨f,fi⟩ := ZF.exists_inclusionInjection Z I (show M.MemberSubset t X from fun z hz=>((tr z).mp hz).1)
  have ta := (dom t).mpr ⟨fun z hz=>((tr z).mp hz).2,ZF.exists_compositionInjection Z I fi ki⟩
  have stat := zhu_captured_trace_stationary CM hw reg above hH model sub elem wX AX SX aX space
    (fun z hz=>((dom z).mp hz).1) ta tr
  have uni := stat.union_l I Z hw
  have aq := (carrier a).mpr ⟨⟨aV,A,S,uni,stat⟩,fun z hz=>((dom z).mp hz).2⟩
  have hit := ch_hit_of_trace_l uni tr
  let ψ := BinarySchema.identityValue
  let σ : Env M 0 := ⟨Fin.elim0,fun _=>a⟩
  obtain ⟨f,ff,fr⟩ := ZFC.uniformize_formula_l I CM ψ σ (X:=a) (Y:=a) (fun s hs=>
    ⟨s,hs,(Formula.denote_identityValue_iff Z.1 σ s s).mpr rfl⟩)
  have idf : ZhuIdentityGraph a f := by
    refine ⟨fn0_of_function_l (ZF.modelsKP Z) ff,?_⟩
    intro s hs
    obtain ⟨z,_,sz⟩ := ff.2.2 s hs
    exact (Formula.denote_identityValue_iff Z.1 σ s z).mp (fr s z sz) ▸ sz
  have fH := ZFC.h_relation_l CM hw reg above hH (sub.subset _ aX) (sub.subset _ aX) idf.1.1
  let ρ : Env M 1 := ⟨fun _=>a,fun _=>a⟩
  let φ : Delta0UnarySchema 1 := {
    code := closedₛ zhu_identity_graph_m (.bound 1) .newest
    delta0 := deltaₛ zhu_identity_graph_delta .. }
  have read F : φ.toUnarySchema.denote ρ F ↔ ZhuIdentityGraph a F := by
    simp only [φ,schema_eval,zhu_identity_graph_read Z.1]
    rfl
  obtain ⟨F,FX,hh⟩ := mh_delta_witness_l I Z hw (ZF.h_transitive_l I Z hH) model sub elem φ ρ
    (fun _=>aX) fH ((read f).mpr idf)
  obtain ⟨fn,fr⟩ := (read F).mp hh
  exact ⟨t,⟨a,(gr a).mpr ⟨aq,aX,t,ta,hit⟩,F,FX,a,aX,fn,t,ta,hit,fr t ta⟩,tr⟩

#print axioms zhu_stage_hit_set
#print axioms zhu_eval_trace
end UltimateL.RouteCol
