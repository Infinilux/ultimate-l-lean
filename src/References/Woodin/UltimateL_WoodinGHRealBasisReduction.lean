import UltimateL_WoodinGHGraphBasis
import UltimateL_WoodinGHRealGraphMatrix
import UltimateL_WoodinGHRowReal

/-! All graph-code prerequisites are reduced to an ordinary real-
parameter low-basis assertion. The same relative model, its actual
reals and its original UB-generated seed are used throughout. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse

/-- Only one free set-of-reals predicate is used, with three fixed real
parameters. No parameter for the original seed, E's graph, or a scale
on another set of reals is added. -/
def GhRealBasisPrinciple : Prop := GhForRelative fun {L} _ R =>
  ∀ (φ : Rt_form_m 3) x f g,
    (∀ i, L.mem ([x,f,g].get i) R) →
    (∃ E, L.MemberSubset E R ∧
      Rt_truth_d E R φ (fun i => [x,f,g].get i)) →
    ∃ E, L.MemberSubset E R ∧
      Rt_truth_d E R φ (fun i => [x,f,g].get i) ∧ GhDelta21 R x f g E

set_option maxHeartbeats 1200000 in
theorem gh_graph_basis_of_real_basis (basis : GhRealBasisPrinciple) : GhGraphBasis := by
  intro V C count pc ω R A S real sub ub t D LZ w r f g x upper lower idx xr φ cl initial
  let L := relativeModel D S
  let B := la_model_zf_l S D t.transitive
  let U := t.real D
  let e : FullMap L V := ⟨Subtype.val,(la_inner_l D t.transitive).inj,(la_inner_l D t.transitive).full⟩
  let i := ghHodIncl B
  let HZ := ZFC.models_zf_l (hod_zfc B)
  obtain ⟨E,P,test⟩ := initial
  have eq : ω = e.map w.val := real.1.eq_l D.1
    (image_omega_kp_l e.map e.inj e.full B (ZF.modelsKP D) upper.1)
  have full : Baire_d (pairs C) (e.map w.val) (e.map U) := eq ▸ real
  have up := idx.image_l HZ B i.map i.inj i.full lower.1
  have xx := real_image B i.inj i.full HZ lower upper xr
  let ψ := gh_real_graph_test_t gh_row_real_t φ cl
  have actual : Rt_truth_d E U ψ (fun j => [x.val,f.val,g.val].get j) :=
    (gh_real_graph_test_truth B upper up test.1 test.2.1
      (fun a y ar yr => gh_row_real_truth B C e upper full up test.1 ar yr test.2.1) xx cl).mpr test
  have vs : ∀ j, L.mem ([x.val,f.val,g.val].get j) U :=
    Fin.cases xx (Fin.cases ((upper.2 f.val).mpr (fn0_function_l (ZF.modelsKP B) up.fst))
      (Fin.cases ((upper.2 g.val).mpr (fn0_function_l (ZF.modelsKP B) up.snd)) (fun j => j.elim0)))
  obtain ⟨E',eSub,low,defs⟩ := basis V C count pc real sub ub t ψ x.val f.val g.val vs ⟨E,test.1,actual⟩
  obtain ⟨P',_,read⟩ := hc_name_edges B (ω:=w.val) (R:=U) (f:=f.val) (g:=g.val) (E:=E')
  have t' : GhGraphTest B w.val U f.val g.val x.val E' P' φ :=
    (gh_real_graph_test_truth B upper up eSub read
      (fun a y ar yr => gh_row_real_truth B C e upper full up eSub ar yr read) xx cl).mp low
  exact ⟨E',P',t',defs⟩

theorem gh_code_basis_of_real_basis (basis : GhRealBasisPrinciple) : GhCodeBasis :=
  gh_basis_of_graph_basis (gh_graph_basis_of_real_basis basis)

#print axioms gh_graph_basis_of_real_basis
#print axioms gh_code_basis_of_real_basis
end UltimateL.Intro.RankMarker
