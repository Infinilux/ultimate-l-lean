import UltimateL_WoodinSteelSharpTrace
/-! Choice in a full inner L(C,R), almost everywhere for the external
trace supplied by Steel's relative real-section argument. -/
namespace UltimateL.Intro.RankMarker.SteelCaseTwo
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
def TraceChoice (κ : M.Domain) (U : M.Domain → Prop) : Prop :=
  ∀ {n : Nat} (φ : BinarySchema n) (ρ : Env M n),
    (∀ i, M.mem i κ → ∃ x, φ.denote ρ i x) →
    ∃ Y F D, M.IsSetFunctionFromTo J F κ Y ∧ U D ∧
      ∀ i x, M.mem i D → Rd_entry_d i x F → φ.denote ρ i x

variable {ω R A S κ : M.Domain} {U : M.Domain → Prop}

set_option maxHeartbeats 1200000 in
include Z in
theorem trace_almost_choice (real : Baire_d J ω R) (sub : M.MemberSubset A R)
    (seed : Seed (M := M) A R S) (all : ∀ x, La_d (M := M) S x)
    (rows : ∀ P, ∃ i, M.mem i κ ∧ ∃ D, U D ∧ ∀ j, M.mem j D → GhRealSame (M:=M) R P i j) :
    TraceChoice Z κ U := by
  intro n φ ρ total
  obtain ⟨B,collect⟩ := ZF.collection_exists_d Z φ ρ κ total
  obtainₛ W,w := ⟪κ ∪ B⟫
  obtain ⟨P,_,law⟩ := ZF.exists_setRelationOn_of_denote Z J φ ρ W
  obtainₛ T,t := ⟪κ ∪ R⟫
  obtainₛ Q,_qr,q := ⟪i,r ∈ T | ∃ u, Formula.satisfies_isOrdinal_iff(u) ∧
    GhAdmissible(P,B,A,i,r,u)⟫ using J
  obtain ⟨j,jk,D,du,h⟩ := rows Q
  obtain ⟨a,ab,hit⟩ := collect j jk
  obtain ⟨u,r,ou,rr,read⟩ := gh_one_real_parameter Z real sub seed (all a)
  have ja := (law j a).mpr ⟨(w j).mpr (.inl jk),(w a).mpr (.inr ab),hit⟩
  have jr := (q j r).mpr ⟨(t j).mpr (.inl jk),(t r).mpr (.inr rr),u,ou,a,ab,ja,read⟩
  obtainₛ (point) F,fn,spec := ⟪i ∈ κ ↦ x ∈ B |
    (i ∈ D ∧ GhLeastValue(P,B,A,i,r,x)) ∨ (¬ i ∈ D ∧ GhEqual(x,a))⟫ using J
  case value =>
    intro i _
    by_cases id : M.mem i D
    · obtain ⟨x,v⟩ := gh_least_value Z ((q i r).mp ((h i id r rr).mp jr)).2.2
      exact ⟨x,v.1,.inl ⟨id,v⟩,fun y g =>
        gh_least_value_unique Z v (g.resolve_right (fun k => k.1 id)).2⟩
    · exact ⟨a,ab,.inr ⟨id,rfl⟩,fun y g => Eq.symm (g.resolve_left (fun k => id k.1)).2⟩
  refine ⟨B,F,D,fn,du,?_⟩
  intro i x id ix
  have v := (((spec i x).mp ix).2.resolve_right (fun k => k.1 id)).2
  exact ((law i x).mp v.2.1).2.2

end UltimateL.Intro.RankMarker.SteelCaseTwo
