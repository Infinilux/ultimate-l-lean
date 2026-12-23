import UltimateL_WoodinGHTraceSyntax
import UltimateL_WoodinGHRealBasisReduction

/-! Compile the marked graph sentence into the ordinary language
with exactly the three real parameters x, f and g. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

noncomputable def ghTraceReal (φ : Formula 1 2) (cl : φ.FreeClosed) : Rt_form_m 3 :=
  kc_rt_rename_m (ghFourReal (kh_rename_m (ghTraceHC φ cl) (fun i => [1,2,3,4].get i)))
    (fun i => [0,0,1,2].get i)

private theorem gh_trace_real_truth_from_row {ω R f g E x : M.Domain} (real : Baire_d J ω R)
    (row : ∀ ψ : Kh_form_m 5, Rt_truth_d E R (ghFourReal ψ) (fun j => [x,x,f,g].get j) ↔
      Kh_truth_d E (Kh_counted_d ω) ψ (fun j => [x,x,ω,f,g].get j))
    (idx : Kc_index_d J ω f g)
    (sub : M.MemberSubset E R) (xr : M.mem x R) (φ : Formula 1 2) (cl : φ.FreeClosed) :
    Rt_truth_d E R (ghTraceReal φ cl) (fun i => [x,f,g].get i) ↔
      GhTraceGraph Z ω R f g x E φ := by
  let ψ := kh_rename_m (ghTraceHC φ cl) (fun i : Fin 4 => ([1,2,3,4] : List (Fin 5)).get i)
  let v : Fin 3 → M.Domain := fun i => [x,f,g].get i
  have eq : v ∘ (fun i : Fin 4 => [0,0,1,2].get i) = fun i => [x,x,f,g].get i :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))))
  have eq' : (fun j : Fin 5 => [x,x,ω,f,g].get j) ∘ (fun i : Fin 4 => [1,2,3,4].get i) =
      fun i => [x,ω,f,g].get i := funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))))
  have h := kc_rt_rename_truth_l (ghFourReal ψ) (fun i => [0,0,1,2].get i) E R v
  rw [eq] at h
  have h' := kh_rename_truth_l (M := M) (A := E) (P := Kh_counted_d ω) (ghTraceHC φ cl)
    (fun i => [1,2,3,4].get i) (fun j : Fin 5 => [x,x,ω,f,g].get j)
  rw [eq'] at h'
  exact h.trans ((row ψ).trans
    (h'.trans (gh_trace_hc_truth Z real idx xr sub φ cl)))

theorem gh_trace_real_truth {V : Structure.{0}} (C : V.Models ZFC)
    (e : FullMap M V) {ω R f g E x : M.Domain} (real : Baire_d J ω R)
    (full : Baire_d (pairs C) (e.map ω) (e.map R)) (idx : Kc_index_d J ω f g)
    (sub : M.MemberSubset E R) (xr : M.mem x R) (φ : Formula 1 2) (cl : φ.FreeClosed) :
    Rt_truth_d E R (ghTraceReal φ cl) (fun i => [x,f,g].get i) ↔
      GhTraceGraph Z ω R f g x E φ :=
  gh_trace_real_truth_from_row Z real (gh_four_real_truth Z C e real full idx sub xr xr) idx sub xr φ cl

/-- The graph decoder can be read inside the ZF + DC model itself. -/
theorem gh_trace_real_truth_dc {ω R f g E x : M.Domain} (real : Baire_d J ω R)
    (dc : Dc_d J ω) (idx : Kc_index_d J ω f g)
    (sub : M.MemberSubset E R) (xr : M.mem x R) (φ : Formula 1 2) (cl : φ.FreeClosed) :
    Rt_truth_d E R (ghTraceReal φ cl) (fun i => [x,f,g].get i) ↔
      GhTraceGraph Z ω R f g x E φ :=
  gh_trace_real_truth_from_row Z real (gh_four_real_truth_dc Z real dc idx sub xr xr) idx sub xr φ cl

attribute [irreducible] ghTraceReal

set_option maxHeartbeats 900000 in
theorem gh_marked_basis_of_real_basis (basis : GhRealBasisPrinciple) : GhMarkedBasis := by
  intro V C count pc ω R A S real sub ub t D LZ w r f g x upper lower idx xr φ cl initial
  let L := relativeModel D S
  let B := la_model_zf_l S D t.transitive
  let U := t.real D
  let e : FullMap L V := ⟨Subtype.val,(la_inner_l D t.transitive).inj,(la_inner_l D t.transitive).full⟩
  let i := ghHodIncl B
  let HZ := ZFC.models_zf_l (hod_zfc B)
  obtain ⟨E,P,test,mark⟩ := initial
  have eq : ω = e.map w.val := real.1.eq_l D.1
    (image_omega_kp_l e.map e.inj e.full B (ZF.modelsKP D) upper.1)
  have full : Baire_d (pairs C) (e.map w.val) (e.map U) := eq ▸ real
  have up := idx.image_l HZ B i.map i.inj i.full lower.1
  have xx := real_image B i.inj i.full HZ lower upper xr
  have actual := (gh_trace_real_truth B C e upper full up test.1 xx φ cl).mpr ⟨P,test,mark⟩
  have vs : ∀ j, L.mem ([x.val,f.val,g.val].get j) U :=
    Fin.cases xx (Fin.cases ((upper.2 f.val).mpr (fn0_function_l (ZF.modelsKP B) up.fst))
      (Fin.cases ((upper.2 g.val).mpr (fn0_function_l (ZF.modelsKP B) up.snd)) (fun j => j.elim0)))
  obtain ⟨E',eSub,low,defs⟩ := basis V C count pc real sub ub t (ghTraceReal φ cl)
    x.val f.val g.val vs ⟨E,test.1,actual⟩
  obtain ⟨P',test',mark'⟩ := (gh_trace_real_truth B C e upper full up eSub xx φ cl).mp low
  exact ⟨E',P',test',mark',defs⟩

#print axioms gh_trace_real_truth
#print axioms gh_trace_real_truth_dc
#print axioms gh_marked_basis_of_real_basis
end UltimateL.Intro.RankMarker
