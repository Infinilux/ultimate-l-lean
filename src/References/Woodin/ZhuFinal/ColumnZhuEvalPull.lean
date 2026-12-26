import ColumnZhuCaptureStages

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 2500000

set_predicate ZhuPulledGraph / zhu_pulled_graph_m (a A f B e F) in M satisfies zhu_pulled_graph_read :=
  ⟪fn0_sat_l(e,B,F) ∧ ∀ z ∈ e, ∃ t ∈ a, ∃ y ∈ B,
    ZhuIntersectBounded(A,z,t) ∧ rd_entry0_sat_l(t,y,f) ∧ rd_entry0_sat_l(z,y,F)⟫

theorem zhu_pulled_graph_delta {n} (a A f B e F : Term n) :
    (zhu_pulled_graph_m a A f B e F).IsDelta0 := by
  exact .conj (fn0_delta_l ..) (.forallMem _ (.existsMem _ (.existsMem _
    (.conj (zhu_inter_bounded_delta ..) (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))))))

set_predicate ZhuPullValue / zhu_pull_value_m (a A f z y) in M satisfies zhu_pull_value_read :=
  ⟪∃ t ∈ a, ZhuIntersectBounded(A,z,t) ∧ rd_entry0_sat_l(t,y,f)⟫

/-- Pull a literal representative graph to any common stronger condition,
keeping the new graph in the SAME capturing hull. Its value on the
captured point is exactly the old evaluated value. -/
theorem zhu_eval_pull_graph
    {w χ H c R X d T a A f B e U t s y : M.Domain}
    (hw : M.IsOmega w) (reg : M.IsRegularCardinal I χ) (above : M.mem w χ)
    (hH : H_d I χ H) (model : Smem_d I c H R)
    (sub : Ssub_d I c d H R X T) (elem : Selem_d I w c d)
    (aX : M.mem a X) (AX : M.mem A X) (fX : M.mem f X) (bX : M.mem B X) (eX : M.mem e X)
    (fn : Fn0_d a B f)
    (au : M.IsUnionOf A a) (eu : M.IsUnionOf U e) (le : Ft_le_d e a)
    (te : M.mem t e) (sa : M.mem s a)
    (tt : Sp_inter_d U X t) (st : Sp_inter_d A X s) (sy : Rd_entry_d s y f) :
    ∃ F,M.mem F X∧Fn0_d e B F∧Rd_entry_d t y F := by
  have le' := ft_le_read_l Z.1 eu au le
  let ψ : BinarySchema 3 := {code := closedₛ zhu_pull_value_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest}
  let ρ : Env M 3 := ⟨fun i=>[a,A,f].get i,fun _=>a⟩
  have rd z y : ψ.denote ρ z y ↔ ∃ u,M.mem u a∧Sp_inter_d A z u∧Rd_entry_d u y f := by
    simp only [ψ,schema_eval,zhu_pull_value_read Z.1]
    exact ⟨fun ⟨u,ua,b,fy⟩=>⟨u,ua,zhu_inter_bounded_iff.mp b,fy⟩,
      fun ⟨u,ua,b,fy⟩=>⟨u,ua,zhu_inter_bounded_iff.mpr b,fy⟩⟩
  obtain ⟨F,Fn,choose⟩ := ZFC.uniformize_formula_l I CM ψ ρ (X:=e) (Y:=B) (by
    intro z ze
    obtain ⟨u,ua,proj⟩ := le'.2 z ze
    obtain ⟨x,xb,ux⟩ := fn.2.1 u ua
    exact ⟨x,xb,(rd z x).mpr ⟨u,ua,proj,ux⟩⟩)
  have good : ZhuPulledGraph a A f B e F := by
    refine ⟨fn0_of_function_l (ZF.modelsKP Z) Fn,?_⟩
    intro z ze
    obtain ⟨x,xb,zx⟩ := Fn.2.2 z ze
    obtain ⟨u,ua,proj,ux⟩ := (rd z x).mp (choose z x zx)
    exact ⟨u,ua,x,xb,zhu_inter_bounded_iff.mpr proj,ux,zx⟩
  have FH := ZFC.h_relation_l CM hw reg above hH (sub.subset e eX) (sub.subset B bX)
    (fn0_of_function_l (ZF.modelsKP Z) Fn).1
  let η : Env M 5 := ⟨fun i=>[a,A,f,B,e].get i,fun _=>a⟩
  let φ : Delta0UnarySchema 5 := {
    code := closedₛ zhu_pulled_graph_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) .newest
    delta0 := deltaₛ zhu_pulled_graph_delta .. }
  have read x : φ.toUnarySchema.denote η x ↔ ZhuPulledGraph a A f B e x := by
    simp only [φ,schema_eval,zhu_pulled_graph_read Z.1]
    rfl
  obtain ⟨F',FX,fg⟩ := mh_delta_witness_l I Z hw (ZF.h_transitive_l I Z hH) model sub elem φ η
    (Fin.cases aX (Fin.cases AX (Fin.cases fX (Fin.cases bX (Fin.cases eX (fun i=>Fin.elim0 i))))))
    FH ((read F).mpr good)
  obtain ⟨ff,rows⟩ := (read F').mp fg
  obtain ⟨s',s'a,y',_,pr,sv,tv⟩ := rows t te
  have eq := (zhu_inter_bounded_iff.mp pr).unique_l Z.1 (tt.restrict_l le'.1 st)
  have yy : y' = y := fn.2.2 s sa y' (fn.bound_l sv).2 y (fn.bound_l sy).2 (eq ▸ sv) sy
  exact ⟨F',FX,ff,yy ▸ tv⟩

#print axioms zhu_eval_pull_graph
end UltimateL.RouteCol
