import UltimateL_WoodinGHPathBit
import UltimateL_WoodinGHPathPair
import UltimateL_WoodinGHCandidateRelation
import UltimateL_WoodinGHHomogeneousComplement

/-! Build an OD graph on a product alphabet. A path carries both
a tree branch and ordinal labels bounding the membership relation
decoded from its second real. Its first real is the output. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax

variable {w R κ P δ A G T f g B L U x y i j a b c t r s n m u v p q z : M.Domain}
variable (hw : M.IsOmega w) (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
variable (pr : M.IsCartesianProduct J P w κ) (outer : M.IsCartesianProduct J A P δ)
    (words : Fseq_space_d J w P G)
variable {l d : M.Domain → M.Domain} (co : GhCoordinates (M:=M) w l d)

variable (out : ∀ b, Fn0_d w w b → ∀ x, Rd_entry_d (M:=M) b x L ↔ x = l b)
    (code : ∀ b, Fn0_d w w b → ∀ u, Rd_entry_d (M:=M) b u U ↔ u = d b)

set_option maxHeartbeats 2100000 in
set_predicate GhRankedPath / ghRankedPath_m (w κ P δ A G T f g L U z x) in M :=
  ⟪Fn0_d(w,A,z) ∧ Fn0_d(w,w,x) ∧ ∃ y r b c u,
    Fn0_d(w,P,y) ∧ Fn0_d(w,δ,r) ∧ Td_zip_d(y,r,z) ∧
    Fn0_d(w,w,b) ∧ Fn0_d(w,κ,c) ∧ Td_zip_d(b,c,y) ∧ Branch_d(G,T,y) ∧
    rd_entry0_sat_l(b,x,L) ∧ rd_entry0_sat_l(b,u,U) ∧ GhPathRanks(f,g,u,r)⟫

include real words in
set_option maxHeartbeats 3100000 in
theorem gh_ranked_path_graph (ok : M.IsOrdinal κ) (hp : Hod_d P) (ord : M.IsOrdinal δ)
    (ha : Hod_d A) (ot : Od_d T) (of' : Od_d f) (og : Od_d g) (ol : Od_d L) (ou : Od_d U) :
    ∃ B, Od_d B ∧ ∀ z x, Rd_entry_d z x B ↔ GhRankedPath (M:=M) w κ P δ A G T f g L U z x := by
  let φ : BinarySchema 11 := ⟨closedₛ ghRankedPath_m (.bound 2) (.bound 3) (.bound 4)
    (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 10) (.bound 11)
    (.bound 12) (.bound 1) .newest⟩
  let ρ : Env M 11 := ⟨fun i => [w,κ,P,δ,A,G,T,f,g,L,U].get i,fun _ => w⟩
  have os : ∀ i, Od_d (ρ.bound i) :=
    Fin.cases (od_ordinal_l Z (real.1.isOrdinal K)) (Fin.cases (od_ordinal_l Z ok)
      (Fin.cases (hod_od_l hp) (Fin.cases (od_ordinal_l Z ord)
      (Fin.cases (hod_od_l ha) (Fin.cases (gh_words_od Z real.1 (hod_od_l hp) words)
      (Fin.cases ot (Fin.cases of' (Fin.cases og (Fin.cases ol (Fin.cases ou
        (fun i => i.elim0)))))))))))
  obtain ⟨Y,oy,space⟩ := gh_search_domain Z real.1 (gh_baire_od Z real) (hod_od_l ha)
  obtain ⟨B,ob,graph⟩ := gh_od_relation Z φ real.1 ρ
    (GhRankedPath (M:=M) w κ P δ A G T f g L U) (by
      intro z x
      simp only [φ,schema_eval,ghRankedPath_sat_l Z.1]
      rfl) oy os
  exact ⟨B,ob,fun z x => (graph z x).trans ⟨fun h => h.2.2,fun h =>
    ⟨(space z).mpr (.inr h.1),(space x).mpr (.inl ((real.2 x).mpr
      (fn0_function_l K h.2.1))),h⟩⟩⟩

#print axioms gh_ranked_path_graph
end UltimateL.Intro.RankMarker
