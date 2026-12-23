import UltimateL_WoodinGHHcTruthCert
import UltimateL_WoodinGHHcTruthPack

/-! Reading a certificate is sound for arbitrary HC formulas,
including unbounded quantification over HC. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative
open Pmax
variable {a b w D R q t f g i j x z A r : M.Domain}
variable (dc : Dc_d J w) (real : Baire_d J w R)
noncomputable def ghHcCompiled (φ : Kh_form_m 2) : Rt_form_m 4 :=
  kc_hc_compile_m φ 0 1 (fun i => [2,3].get i)

variable (φ : Kh_form_m 2)
local_alias "Test" => ghHcCompiled φ

include real dc in
set_option maxHeartbeats 1700000 in
theorem gh_hc_compiled (ar : M.MemberSubset A R) (zero : ∀ t, ¬ M.mem t z)
    (zw : M.mem z w) (idx : Kc_index_d J w f g)
    (nx : Kh_name_d w z f g a x) (nq : Kh_name_d w z f g b q) :
    GhRTFour Test A R f g a b ↔
      Kh_truth_d A (Kh_counted_d w) φ (fun i => [x,q].get i) := by
  have space (r) : M.mem r R ↔ Fn0_d w w r :=
    (real.2 r).trans ⟨fn0_of_function_l K,fn0_function_l K⟩
  exact kc_hc_compile_truth_l Z real.1 dc zero zw space ar φ (0 : Fin 4) 1
    (fun i => [2,3].get i) (fun j => [f,g,a,b].get j) (fun i => [x,q].get i)
    idx (Fin.cases nx (Fin.cases nq (fun j => j.elim0)))

include real dc in
set_option maxHeartbeats 1600000 in
theorem gh_hc_cert_read (ar : M.MemberSubset A R) (cert : GhHcCert (M:=M) Test w R A D x q) :
    M.mem x R ∧ Kh_truth_d A (Kh_counted_d w) φ (fun i => [x,q].get i) := by
  obtain ⟨xr,z,zw,empty,f,_,g,_,a,_,b,_,idx,nx,nq,truth⟩ := cert
  have zero (t) (tz : M.mem t z) := empty t tz tz
  exact ⟨xr,(gh_hc_compiled Z dc real φ ar zero zw (gh_hc_index_read Z real.1 idx)
    (gh_hc_name_read nx) (gh_hc_name_read nq)).mp truth⟩

#print axioms gh_hc_compiled
#print axioms gh_hc_cert_read
end UltimateL.Intro.RankMarker
