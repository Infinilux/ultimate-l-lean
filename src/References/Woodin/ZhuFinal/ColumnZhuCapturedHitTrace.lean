import ColumnZhuHighRankCapture
import ColumnZhuEvalTrace

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 3300000
variable {w η C A : M.Domain} {Φ : List Lr_formula}

/-- The very point accepted by a captured stationary condition is
an actual value of the cofinal evaluation. -/
theorem ZhuFiniteAdequateCapture.hit_point
    (S : ZhuFiniteAdequateCapture CM w η C A Φ) (hw : M.IsOmega w)
    {b t : M.Domain} (bg : M.mem b S.G) (tb : M.mem t b)
    (hit : Ch_hit_d b S.X t) : M.mem t S.E := by
  have bX := S.Gsub b bg
  let ψ := BinarySchema.identityValue
  let σ : Env M 0 := ⟨Fin.elim0,fun _=>b⟩
  obtain ⟨f,ff,fr⟩ := ZFC.uniformize_formula_l I CM ψ σ (X:=b) (Y:=b)
    (fun s hs=>⟨s,hs,(Formula.denote_identityValue_iff Z.1 σ s s).mpr rfl⟩)
  have idf : ZhuIdentityGraph b f := by
    refine ⟨fn0_of_function_l (ZF.modelsKP Z) ff,?_⟩
    intro s hs
    obtain ⟨z,_,sz⟩ := ff.2.2 s hs
    exact (Formula.denote_identityValue_iff Z.1 σ s z).mp (fr s z sz) ▸ sz
  have fH := ZFC.h_relation_l CM hw S.reg S.above S.hereditary
    (S.sub.subset _ bX) (S.sub.subset _ bX) idf.1.1
  let ρ : Env M 1 := ⟨fun _=>b,fun _=>b⟩
  let φ : Delta0UnarySchema 1 := {
    code := closedₛ zhu_identity_graph_m (.bound 1) .newest
    delta0 := deltaₛ zhu_identity_graph_delta .. }
  have read F : φ.toUnarySchema.denote ρ F ↔ ZhuIdentityGraph b F := by
    simp only [φ,schema_eval,zhu_identity_graph_read Z.1]
    rfl
  obtain ⟨F,FX,hh⟩ := mh_delta_witness_l I Z hw (ZF.h_transitive_l I Z S.hereditary)
    S.model S.sub S.elem φ ρ (fun _=>bX) fH ((read f).mpr idf)
  obtain ⟨fn,fr⟩ := (read F).mp hh
  exact (S.Eread t).mpr ⟨b,bg,F,FX,b,bX,fn,t,tb,hit,fr t tb⟩

/-- The captured bad hull is the literal intersection with the original
source window and itself is present in the true evaluated set. -/
theorem ZhuFiniteAdequateCapture.captured_bad_point
    (S : ZhuFiniteAdequateCapture CM w η C A Φ) (hw : M.IsOmega w)
    {b X : M.Domain} (bg : M.mem b S.G) (un : M.IsUnionOf X b) :
    ∃t,M.mem t b∧M.mem t S.E∧Sp_inter_d X S.X t := by
  obtain ⟨_,_,t,tb,ht⟩ := (S.Gread b).mp bg
  exact ⟨t,tb,S.hit_point CM hw bg tb ht,fun x=>⟨
    fun hx=>⟨ht.1 x hx,(un x).mpr (ht.2.1 x hx)⟩,
    fun h=>by
      obtain ⟨s,sb,xs⟩ := (un x).mp h.2
      exact ht.2.2 s sb x xs h.1⟩⟩

#print axioms ZhuFiniteAdequateCapture.hit_point
#print axioms ZhuFiniteAdequateCapture.captured_bad_point
end UltimateL.RouteCol
