import ColumnLCFDSquareCut

namespace UltimateL.RouteLCFD
open YesMetaZFC.SetTheory Definitional.Project Internal InnerModel LargeCardinal FilterZF
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 1700000

set_predicate LcfdPair_d / lcfdPair_m (P H i j c) in M :=
  ⟪∃ p ∈ P,kpair0_sat_l(p,i,j) ∧ rd_entry0_sat_l(p,c,H)⟫

theorem lcfdPair_delta {n} (P H i j c:Term n) : (lcfdPair_m P H i j c).IsDelta0 :=
  .existsMem _ (.conj (kpair0_delta_l ..) (rd_entry0_delta_l ..))

set_predicate LcfdEdge_d / lcfdEdge_m (V E i j) in M :=
  ⟪∃ x ∈ V,∃ y ∈ V,rd_entry0_sat_l(i,x,E) ∧ rd_entry0_sat_l(j,y,E) ∧ x ∈ y⟫

theorem lcfdEdge_delta {n} (V E i j:Term n) : (lcfdEdge_m V E i j).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..) (.mem ..))))

set_predicate LcfdInA_d / lcfdInA_m (A E i) in M :=
  ⟪∃ x ∈ A,rd_entry0_sat_l(i,x,E)⟫

theorem lcfdInA_delta {n} (A E i:Term n) : (lcfdInA_m A E i).IsDelta0 :=
  .existsMem _ (rd_entry0_delta_l ..)

-- Mark exactly those named sets that are truly transitive and whose
-- complete incoming name roster is bounded by rho.
set_predicate LcfdMark_d / lcfdMark_m (D V E t ρ) in M :=
  ⟪∃ W ∈ V,rd_entry0_sat_l(t,W,E) ∧ Formula.satisfies_isTransitive_iff(W) ∧
    ∀ i ∈ D, ∀ x ∈ W,rd_entry0_sat_l(i,x,E) → i ∈ ρ⟫

theorem lcfdMark_delta {n} (D V E t ρ:Term n) : (lcfdMark_m D V E t ρ).IsDelta0 :=
  .existsMem _ (.conj (rd_entry0_delta_l ..) (.conj (.forallMem _ (.forallMem _ (.mem ..)))
    (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (.mem ..))))))

set_predicate LcfdCodeBit_d / lcfdCodeBit_m (D V A E P H z o m c) in M :=
  ⟪(∃ i ∈ D,∃ j ∈ D,∃ k ∈ D,LcfdPair_d(P,H,i,j,k) ∧ LcfdPair_d(P,H,z,k,c) ∧ LcfdEdge_d(V,E,i,j)) ∨
    (∃ i ∈ D,LcfdPair_d(P,H,o,i,c) ∧ LcfdInA_d(A,E,i)) ∨
    (∃ t ∈ D,∃ ρ ∈ D,∃ k ∈ D,LcfdPair_d(P,H,t,ρ,k) ∧ LcfdPair_d(P,H,m,k,c) ∧ LcfdMark_d(D,V,E,t,ρ))⟫

theorem lcfdCodeBit_delta {n} (D V A E P H z o m c:Term n) : (lcfdCodeBit_m D V A E P H z o m c).IsDelta0 :=
  .disj (.existsMem _ (.existsMem _ (.existsMem _ (.conj (lcfdPair_delta ..)
    (.conj (lcfdPair_delta ..) (lcfdEdge_delta ..))))))
    (.disj (.existsMem _ (.conj (lcfdPair_delta ..) (lcfdInA_delta ..)))
      (.existsMem _ (.existsMem _ (.existsMem _ (.conj (lcfdPair_delta ..)
        (.conj (lcfdPair_delta ..) (lcfdMark_delta ..)))))))

set_predicate LcfdCode_d / lcfdCode_m (D V A E P H z o m T) in M :=
  ⟪∀ c ∈ D, c ∈ T ↔ LcfdCodeBit_d(D,V,A,E,P,H,z,o,m,c)⟫

theorem lcfdCode_delta {n} (D V A E P H z o m T:Term n) : (lcfdCode_m D V A E P H z o m T).IsDelta0 :=
  .forallMem _ (.iff (.mem ..) (lcfdCodeBit_delta ..))

/-- The single actual ordinal predicate has all positive and negative
edge, A-membership, and complete bounded-transitivity bits. -/
theorem lcfd_code_exists (Z : M.Models ZF) (D V A E P H z o m:M.Domain) :
    ∃ T,M.MemberSubset T D ∧ LcfdCode_d D V A E P H z o m T := by
  let ρ : Env M 9 := ⟨fun i=>[m,o,z,H,P,E,A,V,D].get i,fun _=>D⟩
  let φ : UnarySchema 9 := {code:=closedₛ lcfdCodeBit_m (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  obtain ⟨T,h⟩:=ZF.separation_exists_d Z φ ρ D
  have read c : φ.denote ρ c ↔ LcfdCodeBit_d D V A E P H z o m c :=
    readₛ lcfdCodeBit_sat_l Z.1 ..
  exact ⟨T,fun c hc=>((h c).mp hc).1,fun c hc=>(h c).trans (and_iff_right hc) |>.trans (read c)⟩

include Z

theorem lcfd_pair_read {D P B H i j c:M.Domain}
    (sq:Oc_square_d D P B H) (h:LcfdPair_d P H i j c) : Oc_pair_d I i j c :=
  ((sq.codes_l Z i j c).mpr h).1

theorem lcfd_pair_injective {D P B H i j k l c:M.Domain}
    (sq:Oc_square_d D P B H) (h:LcfdPair_d P H i j c) (h':LcfdPair_d P H k l c) : i=k ∧ j=l :=
  oc_pair_injective_l I Z (lcfd_pair_read Z sq h) (lcfd_pair_read Z sq h')

#print axioms lcfd_code_exists
#print axioms lcfd_pair_injective
end UltimateL.RouteLCFD
