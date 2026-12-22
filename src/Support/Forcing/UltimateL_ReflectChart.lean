import UltimateL_CountableBoxApplication

/-!
# Reflecting the grounded counterexample

Before passing to a countable elementary submodel we strengthen once, so
that a single ground condition decides the chart and the bad witness.
The original generic need not restrict to a generic on the submodel.
-/
namespace UltimateL.CoveringInternal
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Prelim UltimateL.Maximality UltimateL.Sealing UltimateL.Intro
open UltimateL.CollapseTrace
universe u v
variable {D : Structure.{u}} (C : D.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

set_predicate HighAbove / highAbove_m (μ) in D using I, Z.1 satisfies highAbove_sat_l :=
  ⟪∃ θ, μ ∈ θ ∧ Formula.satisfies_isRegularCardinal_iff(θ) ∧
    Formula.satisfies_isStrongLimitCardinal_iff(θ)⟫

section
variable (φ : Matrix)
attribute [local simp] pi_closed in
set_predicate RawBox / rawBox_m (κ b) in D using
    (piCode φ), (pi_closed φ), C, Z.1 satisfies rawBox_sat_l :=
  ⟪∀ P Q z, cond_order_sat_l(P,Q,z) → directedClosed_sat_l(P,Q,z,κ) →
    ∀ p ∈ P, ¬ Formula.satisfies_extensionalEq_iff_eq(p,z) → (∃ τ:1,
      check_sat_l(p,b,τ[0]) ∧ force_at_anchor_sat_l(τ,P,Q,z,p,p))⟫
end

section
variable {M : Structure.{v}} (CM : M.Models ZFC)
    (j : M.Domain → D.Domain) (pe : Pe_d (M:=M) (N:=D) j)
    {k : Kind} {ω δ V P R κ p X f : M.Domain}
local_alias "ZM" => ZFC.models_zf_l CM
local_alias "IM" => kp_pair_l (ZF.modelsKP ZM)
include pe

theorem reflect_high (high : UnboundedInaccessibles C) : UnboundedInaccessibles CM := by
  intro μ ord
  let ρ : Env M 1 := ⟨fun _ => μ,fun _ => μ⟩
  have hμ : D.IsOrdinal (j μ) := (Formula.satisfies_isOrdinal_iff (image_env_l j ρ) .newest).mp
    ((pe _ (by simp -implicitDefEqProofs) ρ).mp ((Formula.satisfies_isOrdinal_iff ρ .newest).mpr ord))
  exact (highAbove_sat_l CM ρ .newest).mp
    ((pe _ (by simp -implicitDefEqProofs) ρ).mpr
      ((highAbove_sat_l C (image_env_l j ρ) .newest).mpr (high _ hμ)))

theorem reflect_sc (sc : SupercompactAt I (j δ)) : SupercompactAt IM δ := by
  let ρ : Env M 1 := ⟨fun _ => δ,fun _ => δ⟩
  exact (supercompact_sat_l IM ZM.1 ρ .newest).mp
    ((pe _ (supercompact_m_freeClosed _ rfl) ρ).mpr
      ((supercompact_sat_l I Z.1 (image_env_l j ρ) .newest).mpr sc))

theorem reflect_tower (tower : Tower I k (j ω) (j δ) (j V) (j P) (j R))
    (hp : D.mem (j p) (j P)) : Tower IM k ω δ V P R := by
  have gr : OrderGraph M P R := by
    intro a b
    exact (elementary_edge ZM Z j pe).trans ((tower.graph _ _).trans
      (and_congr (mem_iff pe _ _).symm (and_congr (mem_iff pe _ _).symm (le_iff pe _ _).symm)))
  have car : Carrier IM k ω V P := by
    cases k with
    | full =>
      intro x
      exact (mem_iff pe x P).trans ((tower.carrier (j x)).trans
        (full_transfer pe (ZF.modelsKP ZM) (ZF.modelsKP Z) ω V x).symm)
    | countable =>
      intro x
      exact (mem_iff pe x P).trans ((tower.carrier (j x)).trans
        (countable_transfer pe (ZF.modelsKP ZM) (ZF.modelsKP Z) ω V x).symm)
  refine ⟨(omega_transfer pe _).mpr tower.omega,(limit_transfer pe _).mpr tower.limit,
    (rank_transfer pe (ZF.modelsKP ZM) (ZF.modelsKP Z) _ _).mpr tower.rank,
    car,gr,?_,p,(mem_iff pe _ _).mpr hp⟩
  cases k with
  | full => exact ft_order_l ZM car gr
  | countable => exact ct_order_l ZM car gr

theorem reflect_level
    (level : (k = .full → j κ = j δ ∨ D.IsCardinalSuccessor I (j κ) (j ω)) ∧
      (k = .countable → D.IsCardinalSuccessor I (j κ) (j ω))) :
    (k = .full → κ = δ ∨ M.IsCardinalSuccessor IM κ ω) ∧
      (k = .countable → M.IsCardinalSuccessor IM κ ω) := by
  let ρ : Env M 2 := ⟨Fin.cases κ (fun _ => ω),fun _ => κ⟩
  have succ (h : D.IsCardinalSuccessor I (j κ) (j ω)) : M.IsCardinalSuccessor IM κ ω :=
    (Formula.satisfies_isCardinalSuccessor_iff IM ZM.1 ρ .newest (.bound 1)).mp
      ((pe _ (by simp -implicitDefEqProofs) ρ).mpr
       ((Formula.satisfies_isCardinalSuccessor_iff I Z.1 (image_env_l j ρ) .newest (.bound 1)).mpr h))
  refine ⟨fun full => ?_,fun h => succ (level.2 h)⟩
  rcases level.1 full with eq|h
  · left
    exact ZM.1.eq_of_same_members _ _ (fun x =>
      (mem_iff pe x κ).trans (eq.symm ▸ (mem_iff pe x δ).symm))
  exact .inr (succ h)

include C CM in
theorem reflect_graphs (closed : ∀ a r, D.mem a (j P) → Fn0_d a (j X) r → D.mem r (j X))
    (a r : M.Domain) (ma : M.mem a P) (fn : Fn0_d a X r) : M.mem r X := by
  let ρ : Env M 3 := ⟨Fin.cases r (Fin.cases X (fun _ => a)),fun _ => X⟩
  have fn' : Fn0_d (j a) (j X) (j r) :=
    (fn0_sat_l Z.1 (image_env_l j ρ) (.bound 2) (.bound 1) .newest).mp
      ((pe _ (by simp -implicitDefEqProofs) ρ).mp
        ((fn0_sat_l ZM.1 ρ (.bound 2) (.bound 1) .newest).mpr fn))
  exact (mem_iff pe r X).mpr (closed _ _ ((mem_iff pe _ _).mp ma) fn')

theorem reflect_box {φ : Matrix}
    (ok : ∀ t b, Rd_entry_d (M:=D) t b (j f) → MatrixDirectedBox C φ (j κ) b)
    (t b : M.Domain) (edge : Rd_entry_d (M:=M) t b f) :
    MatrixDirectedBox CM φ κ b := by
  let ρ : Env M 2 := ⟨Fin.cases κ (fun _ => b),fun _ => κ⟩
  have h := ok (j t) (j b) ((elementary_edge ZM Z j pe).mp edge)
  exact (rawBox_sat_l CM φ ρ .newest (.bound 1)).mp
    ((pe _ (by simp -implicitDefEqProofs) ρ).mpr
      ((rawBox_sat_l C φ (image_env_l j ρ) .newest (.bound 1)).mpr h))

end
end UltimateL.CoveringInternal
