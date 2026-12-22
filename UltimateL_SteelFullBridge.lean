import UltimateL_SteelFullForced

/-!
# Transport and comparison bridge lemmas for full-tower sealing

Connects `compare_test`, `ub_of_supercompact_tests`, `full_steel`, and
`theorem34_full_wf` into reusable equivalences and packaged corollaries.
No new axioms, no `sorry`, and no countable-tower selection hypothesis.
-/

namespace UltimateL.Sealing
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro
universe u v t

section SpaceComparison
variable {K : Structure.{t}} {D : Structure.{v}} (e : FullMap K D)
local_alias "i" => e.map

/-- Transfer `Topology` forward when every subset of `i T` lies in the range of `e`. -/
theorem topology_of_image (X T : K.Domain)
    (sub : ∀ S, D.MemberSubset S (i T) → ∃ s, i s = S)
    (top : Topology (M := K) X T) :
    Topology (M := D) (i X) (i T) := by
  refine ⟨(image_opens e X T).mp top.1, ?_⟩
  intro S hs
  obtain ⟨s, rfl⟩ := sub S hs
  exact (image_union_at e X T s).mp (top.2 s) hs

/-- Transfer `Topology` backward across any `FullMap` (no subset-surjectivity needed). -/
theorem topology_reflect (X T : K.Domain)
    (top : Topology (M := D) (i X) (i T)) :
    Topology (M := K) X T :=
  ⟨(image_opens e X T).mpr top.1,
    fun s hs => (image_union_at e X T s).mpr (top.2 (i s)) hs⟩

/-- Equivalence of `Topology` across a `FullMap` whose range covers subsets of `i T`. -/
theorem compare_topology_iff (X T : K.Domain)
    (sub : ∀ S, D.MemberSubset S (i T) → ∃ s, i s = S) :
    Topology (M := K) X T ↔ Topology (M := D) (i X) (i T) :=
  ⟨topology_of_image e X T sub, topology_reflect e X T⟩

/-- Single-space certificate transport corollary of `compare_test`. -/
theorem compare_ub_test (a : Extensional K) (b : Extensional D)
    {M : Structure.{u}} (p : FullMap K M) (m : Extensional M)
    (w R A X T f : K.Domain)
    (sub : ∀ S, D.MemberSubset S (i T) → ∃ s, i s = S)
    (graphs : ∀ F, Fn0_d (M := D) (i w) (i T) F → ∃ g, i g = F)
    (ub : Topology (M := D) (i X) (i T) →
      Continuous (M := D) (i w) (i R) (i X) (i T) (i f) →
      ∃ F, BaireCertificate (M := D) (i w) (i R) (i A) (i X) (i T) (i f) F)
    (top : Topology (M := M) (p.map X) (p.map T))
    (cont : Continuous (M := M) (p.map w) (p.map R) (p.map X) (p.map T) (p.map f)) :
    ∃ F, BaireCertificate (M := M) (p.map w) (p.map R) (p.map A)
      (p.map X) (p.map T) (p.map f) F :=
  compare_test e a b p m w R A X T f sub graphs ub top cont

end SpaceComparison

section SupercompactTests
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "I" => pairs C

/-- At a supercompact cardinal `δ` with `V = Vδ`, `UniversalBaire` for sets in `Vδ`
is equivalent to `RankUB` restricted to test spaces and maps in `Vδ`. -/
theorem ub_iff_supercompact_tests {δ V w R A : M.Domain}
    (sc : SupercompactAt I δ) (vr : V_d I δ V)
    (lw : M.mem w V) (lr : M.mem R V) (la : M.mem A V) :
    UniversalBaire (M := M) w R A ↔ RankUB (M := M) w R A V :=
  ⟨fun ub X _ T _ f _ top cont => ub X T f top cont,
    fun test => ub_of_supercompact_tests C sc vr lw lr la test⟩

end SupercompactTests

section FullTowerBridge
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {w δ V P U : M.Domain} {J : M.Domain → Prop}
    (order : ∀ a b, Entry_d M a b U ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
    (g : Generic_d M P U P J)
    (hw : M.IsOmega w) (rank : V_d I δ V) (carrier : Ft_carrier_d I w V P)
    (a : FullPresentation CM order g hw rank carrier)
local_alias "N" => ft_structure_l Z order g
local_alias "D" => extension_l M Z P U P J
local_alias "B" => rt_model_l (M := N) (a.j V) a.ne
local_alias "CN" => ft_models_zfc_l CM hw rank (Ft_carrier_d.refines_l I carrier) order g
local_alias "ZN" => ZFC.models_zf_l CN

/-- In the unbounded full-tower ultrapower `N`, `UniversalBaire` for parameters in `j(Vδ)`
is equivalent to `RankUB` tested only inside `j(Vδ)`. -/
theorem full_ub_iff_rank_tests (sc : SupercompactAt I δ) (u r b : B.Domain) :
    UniversalBaire (M := N) u.val r.val b.val ↔
      RankUB (M := N) u.val r.val b.val (a.j V) := by
  have el : Elementary a.j := full_elementary CM order g hw rank carrier a
  let ρ : Env M 1 := ⟨fun _ => δ, fun _ => δ⟩
  have ns : SupercompactAt (pairs CN) (a.j δ) :=
    (supercompact_sat_l (pairs CN) ZN.1 (image_env_l a.j ρ) .newest).mp
      ((el _ (supercompact_m_freeClosed _ rfl) ρ).mp
        ((supercompact_sat_l I Z.1 ρ .newest).mpr sc))
  have lift : CaptureModel.Elementary M N a.j := by
    intro n φ cl η τ eq
    exact (Formula.closed_env_l φ cl (ρ := τ) (η := image_env_l a.j η) (funext eq)).trans
      (el φ cl η).symm
  have nr := lift.rank (ZF.modelsKP Z) (ZF.modelsKP ZN) rank
  exact ub_iff_supercompact_tests CN ns nr u.property r.property b.property

/-- Combined lift + reflection consequence of `full_steel`: every UB subset of `i(r)` in `D`
has a preimage `b` in `j(Vδ)` that is UB in `N` and satisfies `i(b) = A` and `i(b) ∈ i(x)`. -/
theorem full_steel_lift_and_mem (sc : SupercompactAt I δ) {R Γ : M.Domain}
    (good : TopGamma (M := M) w R Γ)
    (u r x : B.Domain) (hu : u.val = a.j w) (hr : r.val = a.j R) (hx : x.val = a.j Γ)
    (A : D.Domain) (sub : D.MemberSubset A (a.i.map r))
    (ub : UniversalBaire (M := D) (a.i.map u) (a.i.map r) A) :
    ∃ b : B.Domain, a.i.map b = A ∧
      UniversalBaire (M := N) u.val r.val b.val ∧
      D.mem A (a.i.map x) := by
  obtain ⟨b, rfl, _, _⟩ := full_subset_lift CM order g hw rank carrier a r sub
  have bn := full_ub_reflection CM order g hw rank carrier a sc u r b ub
  have mem := full_steel CM order g hw rank carrier a sc good u r x hu hr hx (a.i.map b) sub ub
  exact ⟨b, rfl, bn, mem⟩

/-- Unpack `theorem34_full_wf` directly into its `TowerData`, forcing table, and condition-wise
sealing forcing statements. -/
theorem full_sealing_and_table_wf {M' : Structure.{u}} (C : M'.Models ZFC)
    (wf : WellFounded M'.mem) {w' δ' V' P' U' R' Γ' : M'.Domain}
    (sc : SupercompactAt (pairs C) δ') (pc : Wd_proper_d (pairs C))
    (rank' : V_d (pairs C) δ' V') (real : Baire_d (pairs C) w' R')
    (good : TopGamma (M := M') w' R' Γ')
    (order' : ∀ x y, Entry_d M' x y U' ↔ M'.mem x P' ∧ M'.mem y P' ∧ Ft_le_d (M := M') x y)
    (car' : Ft_carrier_d (pairs C) w' V' P') :
    TowerData C w' δ' P' U' V' ∧
      ∃ T, Table C P' V' T ∧ ∀ p, M'.mem p P' →
        ∃ n t₁ t₂ t₃, Name_d M' P' n ∧ NameData (M := M') P' V' T Γ' p n t₁ t₂ t₃ ∧
          Forces_d M' P' U' P' seals_m ⟨fun i => [n, t₁, t₂, t₃].get i, fun _ => p⟩ p :=
  theorem34_full_wf C wf sc pc rank' real good order' car'

end FullTowerBridge

end UltimateL.Sealing
