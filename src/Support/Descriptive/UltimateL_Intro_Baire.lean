import YesMetaZFC.SetTheory.InnerModel.Recursion.Graph
import YesMetaZFC.SetTheory.Descriptive.Topology.Space

/-!
# Poveda, Definition 3.1: universally Baire subsets of Baire space

All topological spaces and all continuous functions are quantified over
*inside* the model. No compactness or Hausdorff restriction appears in
the supplied text. Reals are functions from the model's ω to itself.

The property of Baire is written as agreement with an open set on the
intersection of countably many dense open sets. Equivalently the symmetric
difference is contained in a countable union of closed nowhere dense sets.
-/

namespace UltimateL.Intro
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Descriptive
universe u
variable {M : Structure.{u}}

section Definitions

set_predicate OpenFamily / openFamily_m (X T) in M :=
  ⟪X ∈ T ∧ (∀ U ∈ T, U ⊆ X) ∧
    ∀ U ∈ T, ∀ V ∈ T, ∃ W ∈ T, ∀ x ∈ X, x ∈ W ↔ x ∈ U ∧ x ∈ V⟫

set_predicate UnionAt / unionAt_m (X T S) in M :=
  ⟪S ⊆ T → ∃ W ∈ T, ∀ x ∈ X, x ∈ W ↔ ∃ U ∈ S, x ∈ U⟫

/-- Taking S empty also supplies the empty open set. -/
set_predicate Topology / topology_m (X T) in M :=
  ⟪OpenFamily(X,T) ∧ ∀ S, UnionAt(X,T,S)⟫

/-- The inverse image of each subbasic cylinder {r : r(i) = j} is open. -/
set_predicate Continuous / continuous_m (w R X T f) in M :=
  ⟪fn0_sat_l(X,R,f) ∧ ∀ i ∈ w, ∀ j ∈ w, ∃ U ∈ T, ∀ x ∈ X,
    x ∈ U ↔ ∃ r ∈ R, rd_entry0_sat_l(x,r,f) ∧ rd_entry0_sat_l(i,j,r)⟫

set_predicate Dense / dense_m (T D) in M :=
  ⟪∀ U ∈ T, ∀ x ∈ U, ∃ y ∈ U, y ∈ D⟫

/-- F is an ω-sequence of dense open sets. -/
set_predicate DenseSequence / denseSequence_m (w T F) in M :=
  ⟪fn0_sat_l(w,T,F) ∧ ∀ i ∈ w, ∀ D ∈ T, rd_entry0_sat_l(i,D,F) → Dense(T,D)⟫

set_predicate ResidualPoint / residualPoint_m (w T F x) in M :=
  ⟪∀ i ∈ w, ∀ D ∈ T, rd_entry0_sat_l(i,D,F) → x ∈ D⟫

/-- Only points of the countable intersection have to agree with U. -/
set_predicate BaireCertificate / baireCertificate_m (w R A X T f F) in M :=
  ⟪DenseSequence(w,T,F) ∧ ∃ U ∈ T, ∀ x ∈ X, ResidualPoint(w,T,F,x) →
    (x ∈ U ↔ ∃ r ∈ R, rd_entry0_sat_l(x,r,f) ∧ r ∈ A)⟫

/-- Quantification over *all* spaces. The separate typing clause A ⊆ R
is in TopPhi and TopGamma, as in the tree presentation. -/
set_predicate UniversalBaire / universalBaire_m (w R A) in M :=
  ⟪∀ X T f, Topology(X,T) → Continuous(w,R,X,T,f) → ∃ F, BaireCertificate(w,R,A,X,T,f,F)⟫

set_predicate TopPhi / topPhi_m (w R Γ) in M :=
  ⟪∀ A ∈ Γ, A ⊆ R ∧ UniversalBaire(w,R,A)⟫

set_predicate TopGamma / topGamma_m (w R Γ) in M :=
  ⟪∀ A, A ∈ Γ ↔ A ⊆ R ∧ UniversalBaire(w,R,A)⟫

end Definitions

/-- Separation on the internal powerset forms the collection Γ∞. -/
theorem topGamma_exists (Z : M.Models ZF) (w R : M.Domain) :
    ∃ Γ, TopGamma (M := M) w R Γ := by
  obtainₛ Γ, hg := ⟪A ∈ 𝒫(R) | UniversalBaire(w,R,A)⟫
  exact ⟨Γ, hg⟩

section Complexity
variable {d : Nat}

theorem openFamily_delta (X T : Term d) : (openFamily_m X T).IsDelta0 :=
  .conj (.mem ..) <| .conj (.forallMem _ (.atom ..)) <|
  .forallMem _ <| .forallMem _ <| .existsMem _ <| .forallMem _ <|
  .iff (.mem ..) (.conj (.mem ..) (.mem ..))

theorem unionAt_delta (X T S : Term d) : (unionAt_m X T S).IsDelta0 :=
  .imp (.atom ..) <| .existsMem _ <| .forallMem _ <|
  .iff (.mem ..) (.existsMem _ (.mem ..))

theorem continuous_delta (w R X T f : Term d) : (continuous_m w R X T f).IsDelta0 :=
  .conj (fn0_delta_l ..) <| .forallMem _ <| .forallMem _ <| .existsMem _ <| .forallMem _ <|
  .iff (.mem ..) <| .existsMem _ <| .conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)

theorem dense_delta (T D : Term d) : (dense_m T D).IsDelta0 :=
  .forallMem _ <| .forallMem _ <| .existsMem _ <| .mem ..

theorem denseSequence_delta (w T F : Term d) : (denseSequence_m w T F).IsDelta0 :=
  .conj (fn0_delta_l ..) <| .forallMem _ <| .forallMem _ <|
  .imp (rd_entry0_delta_l ..) (dense_delta ..)

theorem residualPoint_delta (w T F x : Term d) : (residualPoint_m w T F x).IsDelta0 :=
  .forallMem _ <| .forallMem _ <| .imp (rd_entry0_delta_l ..) (.mem ..)

theorem baireCertificate_delta (w R A X T f F : Term d) :
    (baireCertificate_m w R A X T f F).IsDelta0 :=
  .conj (denseSequence_delta ..) <| .existsMem _ <| .forallMem _ <|
  .imp (residualPoint_delta ..) <| .iff (.mem ..) <|
  .existsMem _ <| .conj (rd_entry0_delta_l ..) (.mem ..)

end Complexity
end UltimateL.Intro
