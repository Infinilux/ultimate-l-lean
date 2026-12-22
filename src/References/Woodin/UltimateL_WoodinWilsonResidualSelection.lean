import UltimateL_WoodinWilsonResidualComplement
import UltimateL_WoodinProbeBudget

/-! # Pick the exact product after seeing the actual probe, before the trees

The arbitrary forcing in the intermediate model need not have been named
in advance or belong to the old model. Pick its ordinal enumeration there
and use an old inaccessible budget dominating that enumeration and the
entire first forcing. This selects one literal combined product for which
the lifted tree pair must be constructed. -/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.CaptureModel UltimateL.CoveringInternal UltimateL.Prelim

universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {P R p : M.Domain} (O : Cond_order_d M P R P)
    (top : ∀ x, M.mem x P → Entry_d M x p R)
    {H : M.Domain → Prop} (h : Generic_d M P R P H) (hp : H p)
local_alias "A" => extension_l M Z P R P H
local_alias "ZA" => preserves_zf_l O Z h
local_alias "J" => kp_pair_l (ZF.modelsKP ZA)
variable (j : FullMap M A) (ground : ∀ x, Gval_d M P R P H x (j.map x))
    (count : ∃ en : Nat → M.Domain, Function.Surjective en)

include O h top hp ground count in
/-- Select the cofinal probe explicitly. The consequent needs the old
signed sections and coverage on the selected product. No coverage of the
actual new poset, and no prior bound for it, occurs among the inputs. -/
theorem product_test_for_arbitrary_residual_probe (high : UnboundedInaccessibles C)
    {w : M.Domain} (hw : M.IsOmega w) {V W : A.Domain} (ordV : Cond_order_d A V W V) :
    ∃ κ μ Q S B D : M.Domain,
      M.IsRegularCardinal I κ ∧ M.IsStrongLimitCardinal I κ ∧ M.mem w κ ∧ M.mem μ κ ∧
      M.CardinalLessOrEqual I P μ ∧ A.CardinalLessOrEqual J V (j.map κ) ∧
      Fseq_space_d I w κ Q ∧ Cond_order_d M Q S Q ∧
      (∀ x y, Entry_d M x y S ↔ M.mem x Q ∧ M.mem y Q ∧ M.MemberSubset y x) ∧
      Prod_d Z P R Q S B D ∧ Cond_order_d M B D B ∧
      ∀ (R₀ X Ω Y F T S₀ : M.Domain), GroundPair Z w R₀ X Ω Y F T S₀ →
        Cr_force_cover_d (M := M) B D w Y F T S₀ →
        ForcesChecked V W complement_m (fun i => [j.map w,j.map Y,j.map F,j.map T,j.map S₀].get i) := by
  let CA := preserves_zfc_l O C h
  obtain ⟨α,f,oa,ff,onto⟩ := ZFC.ordinal_enum_l CA J V
  obtain ⟨g,inj⟩ := ZFC.surjection_bound_l J CA ff onto
  obtain ⟨e,eg,_,κ,_,μ,_,_,_,wk,mk,small,reg,sl,_,_,ak,_,regA,_,_,_⟩ :=
    canonical_probe_budget_in_extension C O h high hw α oa
  have agree : e.map κ = j.map κ := (eg κ).unique_l O Z h (ground κ)
  obtain ⟨i,inc⟩ := ZF.exists_inclusionInjection ZA J (regA.isCardinal.1.transitive.memberSubset ak)
  have size : A.CardinalLessOrEqual J V (j.map κ) :=
    agree ▸ ZF.exists_compositionInjection ZA J inj inc
  obtain ⟨Q,S,fs,u,ord⟩ := fseq_collapse_order_l Z hw κ
  obtain ⟨B,D,prod,op⟩ := product_order_l Z O u
  refine ⟨κ,μ,Q,S,B,D,reg,sl,wk,mk,small,size,fs,u,ord,prod,op,?_⟩
  intro R₀ X Ω Y F T S₀ pair cov
  exact wilson_residual_probe_complement_bounded C prod O u op top h hp j ground count pair
    ⟨reg.isCardinal,wk⟩ mk small fs ord cov ordV size

#print axioms product_test_for_arbitrary_residual_probe
end UltimateL.Intro.WeakCollapse
