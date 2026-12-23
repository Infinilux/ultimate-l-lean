import UltimateL_WoodinGHRealRows

/-! Łoś witnesses modulo the ultrafilter, without choice in the
ambient relative model. Stabilize the set of real parameters first,
then use least ordinal definitions uniformly on a large set. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open InnerModel.Relative

set_predicate GhAdmissible / ghAdmissible_m (P B A i r q) in M using Z, Z.1, J :=
  ⟪∃ x ∈ B, rd_entry0_sat_l(i,x,P) ∧ GhValue(q,A,r,x)⟫

set_predicate GhLeastValue / ghLeastValue_m (P B A i r x) in M using Z, Z.1, J :=
  ⟪x ∈ B ∧ rd_entry0_sat_l(i,x,P) ∧ ∃ q, Formula.satisfies_isOrdinal_iff(q) ∧
    GhValue(q,A,r,x) ∧ ∀ u ∈ q, ¬ GhAdmissible(P,B,A,i,r,u)⟫

variable {ω R A S κ U P B i r : M.Domain}

include Z in
theorem gh_least_value (hit : ∃ q, M.IsOrdinal q ∧ GhAdmissible Z P B A i r q) :
    ∃ x, GhLeastValue Z P B A i r x := by
  obtain ⟨q,oq,h⟩ := hit
  let φ : UnarySchema 5 := ⟨closedₛ ghAdmissible_m (.bound 1) (.bound 2) (.bound 3)
    (.bound 4) (.bound 5) .newest⟩
  let ρ : Env M 5 := ⟨fun j => [P,B,A,i,r].get j,fun _ => r⟩
  have sat u : φ.denote ρ u ↔ GhAdmissible Z P B A i r u := by
    simp only [schema_eval,φ,ghAdmissible_sat_l Z]
    rfl
  obtain ⟨u,ou,hu,low⟩ := ZF.ordinal_min_l Z φ ρ oq ((sat q).mpr h)
  obtain ⟨x,xb,ix,v⟩ := (sat u).mp hu
  exact ⟨x,xb,ix,u,ou,v,fun j ju a => low j ju ((sat j).mpr a)⟩

include Z in
theorem gh_least_value_unique {x y : M.Domain} (h : GhLeastValue Z P B A i r x)
    (k : GhLeastValue Z P B A i r y) : x = y := by
  obtain ⟨xb,ix,q,oq,v,low⟩ := h
  obtain ⟨yb,iy,t,ot,w,first⟩ := k
  rcases KP.ordinal_trichotomy_l K oq ot with rfl|qt|tq
  · exact gh_read_value_unique Z v w
  · exact (first q qt ⟨x,xb,ix,v⟩).elim
  · exact (low t tq ⟨y,yb,iy,w⟩).elim

def GhAlmostChoice (κ U : M.Domain) : Prop :=
  ∀ {n : Nat} (φ : BinarySchema n) (ρ : Env M n),
    (∀ i, M.mem i κ → ∃ x, φ.denote ρ i x) →
    ∃ Y F D, M.IsSetFunctionFromTo J F κ Y ∧ M.mem D U ∧
      ∀ i x, M.mem i D → Rd_entry_d i x F → φ.denote ρ i x

set_option maxHeartbeats 1200000 in
include Z in
theorem gh_almost_choice (real : Baire_d J ω R) (sub : M.MemberSubset A R)
    (seed : Seed (M := M) A R S) (all : ∀ x, La_d (M := M) S x)
    (rows : GhConstantRows (M := M) R κ U) :
    GhAlmostChoice Z κ U := by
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

#print axioms gh_least_value
#print axioms gh_least_value_unique
#print axioms gh_almost_choice
end UltimateL.Intro.RankMarker
