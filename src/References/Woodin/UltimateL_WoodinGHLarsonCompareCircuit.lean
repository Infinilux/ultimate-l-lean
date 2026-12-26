import UltimateL_WoodinGHLarsonCompareGrid

/-! The genuine finite-stage comparison circuit on the actual
ordinal grid: two source copies, negative hits, first hits, no
hits, row values, negative values, comparison pairs, and one root.
The same-stage part consists solely of the two old copied graphs. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive
open UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate GhLarsonCmpEq / ghLarsonCmpEq_m (x y) in M :=
  ⟪Formula.satisfies_extensionalEq_iff_eq(x,y)⟫

set_option maxHeartbeats 3000000 in
set_predicate GhLarsonCmpWire / ghLarsonCmpWire_m (t:assign[8] w δ H₀ H₁ Q k a b l c d) in M :=
  ⟪(GhLarsonCmpEq(k,t[0]) ∧ GhLarsonCmpEq(l,t[0]) ∧ GhLarsonCmpEq(a,c) ∧
      ((GhLarsonCmpEq(c,t[0]) ∧ rd_entry0_sat_l(b,d,H₀)) ∨
       (GhLarsonCmpEq(c,t[1]) ∧ rd_entry0_sat_l(b,d,H₁)))) ∨
    (GhLarsonCmpEq(l,t[1]) ∧ GhLarsonCmpEq(k,t[0]) ∧ GhLarsonCmpEq(a,c) ∧
      rd_entry0_sat_l(d,b,Q)) ∨
    (GhLarsonCmpEq(l,t[2]) ∧ GhLarsonCmpEq(a,c) ∧
      ((GhLarsonCmpEq(k,t[1]) ∧ GhLarsonCmpEq(b,d)) ∨
       (GhLarsonCmpEq(k,t[0]) ∧ ∃ i ∈ d, rd_entry0_sat_l(i,b,Q)))) ∨
    (GhLarsonCmpEq(l,t[3]) ∧ GhLarsonCmpEq(k,t[0]) ∧ GhLarsonCmpEq(a,c) ∧
      GhLarsonCmpEq(d,t[0]) ∧ ∃ i ∈ δ, rd_entry0_sat_l(i,b,Q)) ∨
    (GhLarsonCmpEq(l,t[4]) ∧ GhLarsonCmpEq(a,c) ∧
      ((GhLarsonCmpEq(k,t[2]) ∧ GhLarsonCmpEq(b,d)) ∨
       (GhLarsonCmpEq(k,t[3]) ∧ GhLarsonCmpEq(b,t[0]) ∧ GhLarsonCmpEq(d,w)))) ∨
    (GhLarsonCmpEq(l,t[5]) ∧ GhLarsonCmpEq(k,t[4]) ∧ GhLarsonCmpEq(a,c) ∧
      GhLarsonCmpEq(b,d)) ∨
    (GhLarsonCmpEq(l,t[6]) ∧ GhLarsonCmpEq(k,t[5]) ∧ c ∈ d ∧
      ((GhLarsonCmpEq(a,t[0]) ∧ GhLarsonCmpEq(b,c)) ∨
       (GhLarsonCmpEq(a,t[1]) ∧ GhLarsonCmpEq(b,d)))) ∨
    (GhLarsonCmpEq(l,t[7]) ∧ GhLarsonCmpEq(k,t[6]) ∧
      GhLarsonCmpEq(c,t[0]) ∧ GhLarsonCmpEq(d,t[0]) ∧ a ∈ b)⟫

set_predicate GhLarsonCmpNegative / ghLarsonCmpNegative_m (t:assign[8] L k b) in M :=
  ⟪(GhLarsonCmpEq(k,t[0]) ∧ b ∈ L) ∨ GhLarsonCmpEq(k,t[1]) ∨
    GhLarsonCmpEq(k,t[2]) ∨ GhLarsonCmpEq(k,t[3]) ∨ GhLarsonCmpEq(k,t[5]) ∨ GhLarsonCmpEq(k,t[6])⟫

set_predicate GhLarsonCmpLabel / ghLarsonCmpLabel_m (t:assign[8] F₀ F₁ k a b u) in M :=
  ⟪GhLarsonCmpEq(k,t[0]) ∧
    ((GhLarsonCmpEq(a,t[0]) ∧ rd_entry0_sat_l(b,u,F₀)) ∨
     (GhLarsonCmpEq(a,t[1]) ∧ rd_entry0_sat_l(b,u,F₁)))⟫

set_option maxHeartbeats 9000000 in
set_predicate GhLarsonCmpRawEdge / ghLarsonCmpRawEdge_m
    (t:assign[8] w B δ H₀ H₁ Q p q) in M using Z, I :=
  ⟪∃ k ∈ B, ∃ a ∈ δ, ∃ b ∈ δ, ∃ l ∈ B, ∃ c ∈ δ, ∃ d ∈ δ,
    GhLarsonCmpAddress(k,a,b,p) ∧ GhLarsonCmpAddress(l,c,d,q) ∧
      GhLarsonCmpWire(t,w,δ,H₀,H₁,Q,k,a,b,l,c,d)⟫

set_predicate GhLarsonCmpRawNegative / ghLarsonCmpRawNegative_m (t:assign[8] B δ L p) in M using Z, I :=
  ⟪∃ k ∈ B, ∃ a ∈ δ, ∃ b ∈ δ, GhLarsonCmpAddress(k,a,b,p) ∧ GhLarsonCmpNegative(t,L,k,b)⟫

set_predicate GhLarsonCmpRawLabel / ghLarsonCmpRawLabel_m (t:assign[8] B δ F₀ F₁ p u) in M using Z, I :=
  ⟪∃ k ∈ B, ∃ a ∈ δ, ∃ b ∈ δ, GhLarsonCmpAddress(k,a,b,p) ∧ GhLarsonCmpLabel(t,F₀,F₁,k,a,b,u)⟫

structure GhLarsonCmpCircuit
    (t : Env M 8) (w B δ Words Q H₀ H₁ L F₀ F₁ X H L' F' : M.Domain) : Prop where
  grid : GhLarsonCmpGrid Z B δ X
  edges : ∀ p q, Rd_entry_d p q H ↔ GhLarsonCmpRawEdge Z t w B δ H₀ H₁ Q p q
  negative : ∀ p, M.mem p L' ↔ GhLarsonCmpRawNegative Z t B δ L p
  labels : ∀ p u, Rd_entry_d p u F' ↔ M.mem u Words ∧ GhLarsonCmpRawLabel Z t B δ F₀ F₁ p u

set_option maxHeartbeats 3500000 in
theorem gh_larson_cmp_circuit_exists {B δ : M.Domain} (bo : M.IsOrdinal B) (od : M.IsOrdinal δ)
    (t : Env M 8) (w Words Q H₀ H₁ L F₀ F₁ : M.Domain) :
    ∃ X H L' F' ν, M.IsOrdinal ν ∧ M.MemberSubset X ν ∧
      GhLarsonCmpCircuit Z t w B δ Words Q H₀ H₁ L F₀ F₁ X H L' F' := by
  obtain ⟨X,ν,on,bound,grid⟩ := gh_larson_cmp_grid_exists Z bo od
  obtainₛ H,_hr,he := ⟪p,q ∈ X | GhLarsonCmpRawEdge(t,w,B,δ,H₀,H₁,Q,p,q)⟫ using I
  obtainₛ L',lr := ⟪p ∈ X | GhLarsonCmpRawNegative(t,B,δ,L,p)⟫
  obtainₛ U,uu := ⟪X ∪ Words⟫
  obtainₛ F',_fr,fe := ⟪p,u ∈ U | u ∈ Words ∧ GhLarsonCmpRawLabel(t,B,δ,F₀,F₁,p,u)⟫ using I
  refine ⟨X,H,L',F',ν,on,bound,grid,fun p q => (he p q).trans ⟨fun h => h.2.2,?_⟩,
    fun p => (lr p).trans ⟨And.right,?_⟩,fun p u => (fe p u).trans ⟨fun h => h.2.2,?_⟩⟩
  · intro hit
    have keep := hit
    obtain ⟨k,kb,a,ad,b,bd,l,lb,c,cd,d,dd,pab,qcd,_⟩ := hit
    exact ⟨(grid p).mpr ⟨k,kb,a,ad,b,bd,pab⟩,(grid q).mpr ⟨l,lb,c,cd,d,dd,qcd⟩,keep⟩
  · intro hit
    have keep := hit
    obtain ⟨k,kb,a,ad,b,bd,pab,_⟩ := hit
    exact ⟨(grid p).mpr ⟨k,kb,a,ad,b,bd,pab⟩,keep⟩
  · rintro ⟨uw,hit⟩
    have keep := hit
    obtain ⟨k,kb,a,ad,b,bd,pab,_⟩ := hit
    exact ⟨(uu p).mpr (.inl ((grid p).mpr ⟨k,kb,a,ad,b,bd,pab⟩)),
      (uu u).mpr (.inr uw),uw,keep⟩

namespace GhLarsonCmpCircuit
variable {t : Env M 8} {w B δ Words Q H₀ H₁ L F₀ F₁ X H L' F' : M.Domain}
variable (g : GhLarsonCmpCircuit Z t w B δ Words Q H₀ H₁ L F₀ F₁ X H L' F')
include g

theorem edgeAt {k a b p l c d q : M.Domain}
    (kb : M.mem k B) (ad : M.mem a δ) (bd : M.mem b δ)
    (lb : M.mem l B) (cd : M.mem c δ) (dd : M.mem d δ)
    (pab : GhLarsonCmpAddress Z k a b p) (qcd : GhLarsonCmpAddress Z l c d q) :
    Rd_entry_d p q H ↔ GhLarsonCmpWire (M:=M) t w δ H₀ H₁ Q k a b l c d := by
  refine (g.edges p q).trans ⟨?_,fun h => ⟨k,kb,a,ad,b,bd,l,lb,c,cd,d,dd,pab,qcd,h⟩⟩
  rintro ⟨k',_,a',_,b',_,l',_,c',_,d',_,pab',qcd',h⟩
  obtain ⟨rfl,rfl,rfl⟩ := gh_larson_cmp_address_inj Z pab pab'
  obtain ⟨rfl,rfl,rfl⟩ := gh_larson_cmp_address_inj Z qcd qcd'
  exact h

theorem negativeAt {k a b p : M.Domain}
    (kb : M.mem k B) (ad : M.mem a δ) (bd : M.mem b δ)
    (pab : GhLarsonCmpAddress Z k a b p) :
    M.mem p L' ↔ GhLarsonCmpNegative (M:=M) t L k b := by
  refine (g.negative p).trans ⟨?_,fun h => ⟨k,kb,a,ad,b,bd,pab,h⟩⟩
  rintro ⟨k',_,a',_,b',_,pab',h⟩
  obtain ⟨rfl,rfl,rfl⟩ := gh_larson_cmp_address_inj Z pab pab'
  exact h

theorem labelAt {k a b p u : M.Domain}
    (kb : M.mem k B) (ad : M.mem a δ) (bd : M.mem b δ)
    (pab : GhLarsonCmpAddress Z k a b p) :
    Rd_entry_d p u F' ↔ M.mem u Words ∧ GhLarsonCmpLabel (M:=M) t F₀ F₁ k a b u := by
  refine (g.labels p u).trans (and_congr_right fun _ =>
    ⟨?_,fun h => ⟨k,kb,a,ad,b,bd,pab,h⟩⟩)
  rintro ⟨k',_,a',_,b',_,pab',h⟩
  obtain ⟨rfl,rfl,rfl⟩ := gh_larson_cmp_address_inj Z pab pab'
  exact h
end GhLarsonCmpCircuit

theorem gh_larson_cmp_wire_stage {t : Env M 8} {w δ H₀ H₁ Q k a b l c d : M.Domain}
    (mono : ∀ i j, i<j → M.mem (t.bound i) (t.bound j))
    (wire : GhLarsonCmpWire (M:=M) t w δ H₀ H₁ Q k a b l c d) :
    M.mem k l ∨ (k=t.bound 0 ∧ l=t.bound 0 ∧ a=c ∧
      ((c=t.bound 0 ∧ Rd_entry_d b d H₀) ∨ (c=t.bound 1 ∧ Rd_entry_d b d H₁))) := by
  rcases wire with ⟨rfl,rfl,rfl,h⟩ | ⟨rfl,rfl,_,_⟩ | ⟨rfl,_,⟨rfl,_⟩|⟨rfl,_⟩⟩ |
    ⟨rfl,rfl,_,_,_⟩ | ⟨rfl,_,⟨rfl,_⟩|⟨rfl,_,_⟩⟩ |
    ⟨rfl,rfl,_,_⟩ | ⟨rfl,rfl,_,_⟩ | ⟨rfl,rfl,_,_,_⟩
  · exact .inr ⟨rfl,rfl,rfl,h⟩
  · exact .inl (mono 0 1 (by decide))
  · exact .inl (mono 1 2 (by decide))
  · exact .inl (mono 0 2 (by decide))
  · exact .inl (mono 0 3 (by decide))
  · exact .inl (mono 2 4 (by decide))
  · exact .inl (mono 3 4 (by decide))
  · exact .inl (mono 4 5 (by decide))
  · exact .inl (mono 5 6 (by decide))
  · exact .inl (mono 6 7 (by decide))

#print axioms gh_larson_cmp_circuit_exists
#print axioms gh_larson_cmp_wire_stage
end UltimateL.Intro.RankMarker
