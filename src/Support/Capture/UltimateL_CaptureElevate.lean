import UltimateL_ReflectChart
import UltimateL_PrelimElementaryTable

/-!
# Lifting the ground obstruction along an elementary embedding

All coding is in the original set-theoretic language. In particular,
the box ranges over **all** values of the representing graph upstairs,
including values outside the elementary range.
-/
namespace UltimateL.CoveringInternal
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Prelim UltimateL.Maximality UltimateL.Sealing UltimateL.Intro
open UltimateL.CollapseTrace
universe u v
variable {M : Structure.{u}} {N : Structure.{v}} (CM : M.Models ZFC) (CN : N.Models ZFC)
local_alias "ZM" => ZFC.models_zf_l CM
local_alias "ZN" => ZFC.models_zf_l CN
local_alias "IM" => kp_pair_l (ZF.modelsKP ZM)
local_alias "IN" => kp_pair_l (ZF.modelsKP ZN)

set_predicate FullCarrierUp / fullCarrierUp_m (ω V P) in M using IM, ZM.1
    satisfies fullCarrierUp_sat_l :=
  ⟪∀ x, x ∈ P ↔ ft_cond_sat_l(ω,V,x)⟫
set_predicate CountCarrierUp / countCarrierUp_m (ω V P) in M using IM, ZM.1
    satisfies countCarrierUp_sat_l :=
  ⟪∀ x, x ∈ P ↔ ct_cond_sat_l(ω,V,x)⟫
set_predicate ClosedGraphsUp / closedGraphsUp_m (P X) in M :=
  ⟪∀ a r, a ∈ P → fn0_sat_l(a,X,r) → r ∈ X⟫
section
variable (φ : Matrix)
attribute [local simp] pi_closed in
set_predicate AllBoxes / allBoxes_m (κ f) in M using
    φ, CM, ZM.1 satisfies allBoxes_sat_l :=
  ⟪∀ t b, Rd_entry_d(t,b,f) → rawBox_sat_l(κ,b)⟫
end

variable (j : M.Domain → N.Domain) (pe : Pe_d (M := M) (N := N) j)
    {k : Kind} {ω δ V P R κ X f : M.Domain}
include pe

theorem elevate_sc (sc : SupercompactAt IM δ) : SupercompactAt IN (j δ) := by
  let ρ : Env M 1 := ⟨fun _ => δ,fun _ => δ⟩
  exact (supercompact_sat_l IN ZN.1 (image_env_l j ρ) .newest).mp
    ((pe _ (supercompact_m_freeClosed _ rfl) ρ).mp
      ((supercompact_sat_l IM ZM.1 ρ .newest).mpr sc))

theorem elevate_tower (tower : Tower IM k ω δ V P R) :
    Tower IN k (j ω) (j δ) (j V) (j P) (j R) := by
  have gr := graph_up ZM.1 ZN.1 pe (show OrderGraph M P R from tower.graph)
  have car : Carrier IN k (j ω) (j V) (j P) := by
    let ρ : Env M 3 := ⟨Fin.cases P (Fin.cases V (fun _ => ω)),fun _ => ω⟩
    cases k with
    | full =>
      exact (fullCarrierUp_sat_l CN (image_env_l j ρ) (.bound 2) (.bound 1) .newest).mp
        ((pe _ (by simp -implicitDefEqProofs) ρ).mp
          ((fullCarrierUp_sat_l CM ρ (.bound 2) (.bound 1) .newest).mpr tower.carrier))
    | countable =>
      exact (countCarrierUp_sat_l CN (image_env_l j ρ) (.bound 2) (.bound 1) .newest).mp
        ((pe _ (by simp -implicitDefEqProofs) ρ).mp
          ((countCarrierUp_sat_l CM ρ (.bound 2) (.bound 1) .newest).mpr tower.carrier))
  obtain ⟨p,hp⟩ := tower.nonempty
  refine ⟨(omega_transfer pe _).mp tower.omega,(limit_transfer pe _).mp tower.limit,
    (rank_transfer pe (ZF.modelsKP ZM) (ZF.modelsKP ZN) _ _).mp tower.rank,
    car,gr,?_,j p,(mem_iff pe _ _).mp hp⟩
  cases k with
  | full => exact ft_order_l ZN car gr
  | countable => exact ct_order_l ZN car gr

theorem elevate_level
    (level : (k = .full → κ = δ ∨ M.IsCardinalSuccessor IM κ ω) ∧
      (k = .countable → M.IsCardinalSuccessor IM κ ω)) :
    (k = .full → j κ = j δ ∨ N.IsCardinalSuccessor IN (j κ) (j ω)) ∧
      (k = .countable → N.IsCardinalSuccessor IN (j κ) (j ω)) := by
  let ρ : Env M 2 := ⟨Fin.cases κ (fun _ => ω),fun _ => κ⟩
  have succ (h : M.IsCardinalSuccessor IM κ ω) : N.IsCardinalSuccessor IN (j κ) (j ω) :=
    (Formula.satisfies_isCardinalSuccessor_iff IN ZN.1 (image_env_l j ρ) .newest (.bound 1)).mp
      ((pe _ (by simp -implicitDefEqProofs) ρ).mp
       ((Formula.satisfies_isCardinalSuccessor_iff IM ZM.1 ρ .newest (.bound 1)).mpr h))
  exact ⟨fun full => (level.1 full).imp (congrArg j) succ,fun h => succ (level.2 h)⟩

include CM CN in
theorem elevate_graphs (closed : ∀ a r, M.mem a P → Fn0_d a X r → M.mem r X) :
    ∀ a r, N.mem a (j P) → Fn0_d a (j X) r → N.mem r (j X) := by
  let ρ : Env M 2 := ⟨Fin.cases P (fun _ => X),fun _ => X⟩
  exact (closedGraphsUp_sat_l ZN.1 (image_env_l j ρ) .newest (.bound 1)).mp
    ((pe _ (by simp -implicitDefEqProofs) ρ).mp
      ((closedGraphsUp_sat_l ZM.1 ρ .newest (.bound 1)).mpr closed))

theorem elevate_box {φ : Matrix}
    (ok : ∀ t b, Rd_entry_d (M:=M) t b f → MatrixDirectedBox CM φ κ b) :
    ∀ t b, Rd_entry_d (M:=N) t b (j f) → MatrixDirectedBox CN φ (j κ) b := by
  let ρ : Env M 2 := ⟨Fin.cases κ (fun _ => f),fun _ => κ⟩
  exact (allBoxes_sat_l CN φ (image_env_l j ρ) .newest (.bound 1)).mp
    ((pe _ (by simp -implicitDefEqProofs) ρ).mp
      ((allBoxes_sat_l CM φ ρ .newest (.bound 1)).mpr ok))

variable {W Q T p b w : M.Domain} {φ : Matrix}

include CM CN in
theorem elevate_table (table : Fe_table_d false X P X W Q T) :
    Fe_table_d false (j X) (j P) (j X) (j W) (j Q) (j T) := by
  let ρ : Env M 5 := ⟨fun i => [X,P,W,Q,T].get i,fun _ => X⟩
  exact (chartTable_sat_l ZN false (image_env_l j ρ) (.bound 0) (.bound 1) (.bound 0)
    (.bound 2) (.bound 3) (.bound 4)).mp
    ((pe _ (chartTable_m_freeClosed false _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl) ρ).mp
      ((chartTable_sat_l ZM false ρ (.bound 0) (.bound 1) (.bound 0) (.bound 2)
        (.bound 3) (.bound 4)).mpr table))

theorem elevate_reject (rej : Rejects M P R P p φ b w) :
    Rejects N (j P) (j R) (j P) (j p) φ (j b) (j w) := by
  have h := (elementary_force j pe (reject φ) φ.code.closed (argumentPair M b w)).mp rej
  unfold argumentPair at h
  rw [image_env_push_l] at h
  exact h

end UltimateL.CoveringInternal
