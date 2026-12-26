import ColumnZhuPrefixCutAgree

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 3300000
variable {w η C A : M.Domain} {Φ : List Lr_formula}

theorem zhu_low_all_subsets
    (S : ZhuFiniteAdequateCapture CM w η C A Φ) (hw : M.IsOmega w)
    {δ V D Q Q0 : M.Domain} (vr : V_d I δ V) (qV : M.mem Q V)
    (ve : Rd_entry_d V D S.F0) (qe : Rd_entry_d Q Q0 S.F0)
    {P : M.Domain} (pW : M.mem P S.W0) (pq : M.MemberSubset P Q0) :
    M.mem P D := by
  obtain ⟨P',pe⟩ := S.F0iso.onto P pW
  let ρ : Env M 2 := ⟨fun i=>[P',Q].get i,fun _=>Q⟩
  let τ : Env M 2 := ⟨fun i=>[P,Q0].get i,fun _=>Q0⟩
  let φ : Formula 1 2 := Formula.subset (.bound 0) (.bound 1)
  have tr := zhu_ground_collapse_delta CM hw (ZF.h_transitive_l I Z S.hereditary)
    S.model S.sub S.elem S.W0tr S.F0iso φ (by decide) (.atom ..) ρ τ
    (Fin.cases pe (Fin.cases qe (fun i=>Fin.elim0 i))) ⟨⟨w,S.omegaIn⟩⟩
  have h := (Formula.satisfies_subset_iff ρ (.bound (0:Fin 2)) (.bound 1)).mp
    (tr.mpr ((Formula.satisfies_subset_iff τ (.bound (0:Fin 2)) (.bound 1)).mpr pq))
  exact (S.F0iso.member P' V P D pe ve).mp (v_subset_mem_l I vr qV h)

set_predicate ZhuActualIntersection / zhu_actual_intersection_m (A B P) in M satisfies zhu_actual_intersection_read :=
  ⟪(∀ p∈P,p∈A∧p∈B)∧(∀ p∈A,p∈B→p∈P)⟫

theorem zhu_actual_intersection_delta {n} (A B P : Term n) : (zhu_actual_intersection_m A B P).IsDelta0 :=
  .conj (.forallMem _ (.conj (.mem ..) (.mem ..))) (.forallMem _ (.imp (.mem ..) (.mem ..)))

/-- The finite-reflecting original W0 need not be native ZFC, but the
particular bounded intersection required by its old dense tests is
present and exactly read by the actual hull collapse. -/
theorem zhu_W0_intersection
    (S : ZhuFiniteAdequateCapture CM w η C A Φ) (hw : M.IsOmega w)
    {a b : M.Domain} (aw : M.mem a S.W0) (bw : M.mem b S.W0) :
    ∃ p,M.mem p S.W0∧∀ x,M.mem x p↔M.mem x a∧M.mem x b := by
  obtain ⟨a',ae⟩ := S.F0iso.onto a aw
  obtain ⟨b',be⟩ := S.F0iso.onto b bw
  obtainₛ p,pr := ⟪x∈a' | x∈b'⟫
  have ph := ZF.h_subsets_l I Z S.reg.isLimitOrdinal S.hereditary
    (S.sub.subset _ (S.F0iso.function.bound_l ae).1) p (fun x hx=>((pr x).mp hx).1)
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ zhu_actual_intersection_m (.bound 1) (.bound 2) .newest
    delta0 := deltaₛ zhu_actual_intersection_delta .. }
  let ρ : Env M 2 := ⟨fun i=>[a',b'].get i,fun _=>a'⟩
  have read p : φ.denote ρ p↔ZhuActualIntersection a' b' p := by
    simp only [φ,schema_eval,zhu_actual_intersection_read];rfl
  obtain ⟨p',pX,pp⟩ := mh_delta_witness_l I Z hw (ZF.h_transitive_l I Z S.hereditary)
    S.model S.sub S.elem φ ρ (Fin.cases (S.F0iso.function.bound_l ae).1
      (Fin.cases (S.F0iso.function.bound_l be).1 (fun i=>Fin.elim0 i))) ph
    ((read p).mpr ⟨fun x hx=>(pr x).mp hx,fun x xa xb=>(pr x).mpr ⟨xa,xb⟩⟩)
  obtain ⟨p0,pw,pe⟩ := S.F0iso.function.2.1 p' pX
  let ξ : Env M 3 := ⟨fun i=>[a',b',p'].get i,fun _=>a'⟩
  let ζ : Env M 3 := ⟨fun i=>[a,b,p0].get i,fun _=>a⟩
  let ψ := zhu_actual_intersection_m (.bound (0:Fin 3)) (.bound 1) (.bound 2)
  have truth := zhu_ground_collapse_delta CM hw (ZF.h_transitive_l I Z S.hereditary)
    S.model S.sub S.elem S.W0tr S.F0iso ψ (by decide) (zhu_actual_intersection_delta ..) ξ ζ
    (Fin.cases ae (Fin.cases be (Fin.cases pe (fun i=>Fin.elim0 i)))) ⟨⟨w,S.omegaIn⟩⟩
  have out := (zhu_actual_intersection_read ζ (.bound (0:Fin 3)) (.bound 1) (.bound 2)).mp
    (truth.mp ((zhu_actual_intersection_read ξ (.bound (0:Fin 3)) (.bound 1) (.bound 2)).mpr ((read p').mp pp)))
  exact ⟨p0,pw,fun x=>⟨out.1 x,fun h=>out.2 x h.1 h.2⟩⟩

/-- Actual genericity over a lower old rank extends to the finite
old W0, because every old subset of this bounded prefix occurs in
that rank. No blanket powerset equality between arbitrary models. -/
theorem zhu_low_generic_global
    (S : ZhuFiniteAdequateCapture CM w η C A Φ) (hw : M.IsOmega w)
    {δ V D Q Q0 R0 K : M.Domain} (vr : V_d I δ V) (qV : M.mem Q V)
    (ve : Rd_entry_d V D S.F0) (qe : Rd_entry_d Q Q0 S.F0)
    (gen : Gset_d Q0 R0 Q0 D K) :
    Gset_d Q0 R0 Q0 S.W0 K := by
  refine ⟨gen.proper,gen.inhabited,gen.upward,gen.directed,?_⟩
  intro p hp A0 aw dense
  obtain ⟨P,pW,pr⟩ := zhu_W0_intersection CM S hw (S.F0iso.function.bound_l qe).2 aw
  have pd := zhu_low_all_subsets CM S hw vr qV ve qe pW (fun x hx=>((pr x).mp hx).1)
  have denseP : Dense_d M Q0 R0 Q0 (fun x=>M.mem x P) p := by
    intro x hx
    obtain ⟨r,rr,ra⟩ := dense x hx
    exact ⟨r,rr,(pr r).mpr ⟨rr.1,ra⟩⟩
  obtain ⟨r,rK,rP⟩ := gen.meets p hp P pd denseP
  exact ⟨r,rK,((pr r).mp rP).2⟩

#print axioms zhu_low_all_subsets
#print axioms zhu_W0_intersection
#print axioms zhu_low_generic_global
end UltimateL.RouteCol
