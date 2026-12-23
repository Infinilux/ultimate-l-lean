import UltimateL_WoodinGHExitMeasure

/-! Given a union of pointwise presented sets, each strict prefix is presented and the union is its eventual value for any measure containing all final segments. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded Pmax InnerModel.Relative
variable {w R θ P I F E D G U X Y W H κ η A B x y d i j Λ : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (ok : M.IsOrdinal κ)
    (small : ∀ i, M.mem i κ → GhUnionClosed Z w R θ i)
    (bad : ¬ GhUnionClosed Z w R θ κ)

variable {f g h t u v a b c l k m n r s z V J₀ C L S T N Q o : M.Domain}
    (wk : M.mem w κ)
    (parts : ∀ i, M.mem i κ → ∀ A, GhIndexCell (M := M) R W i A → GhPresented Z w R θ A)
    (union : GhIndexUnion (M := M) R W κ A)

variable (ultra : Maximal_d (ℳ := M) κ V) (cc : FilterZF.Cc_d w κ V)
    (tails : GhFinalSegments (M := M) κ V)
    (inj : M.IsSetInjectionFromTo J L κ X)
    (cols : ∀ i, M.mem i κ → GhPointclass Z w R θ (fun x => Rd_entry_d i x G))

set_predicate GhOrdinalVote / ghOrdinalVote_m (R V G A) in M :=
  ⟪∀ x, x ∈ A ↔ x ∈ R ∧ ∃ B ∈ V, ∀ i ∈ B, rd_entry0_sat_l(i,x,G)⟫

set_predicate GhUnionPrefixes / ghUnionPrefixes_m (κ R W G) in M :=
  ⟪∀ i x, rd_entry0_sat_l(i,x,G) ↔ i ∈ κ ∧ x ∈ R ∧ ∃ j ∈ i, rd_entry0_sat_l(j,x,W)⟫

include Z in
theorem gh_union_prefixes (κ R W : M.Domain) : ∃ G, GhUnionPrefixes (M := M) κ R W G := by
  obtainₛ T,un := ⟪κ ∪ R⟫
  obtainₛ G,_rel,law := ⟪i,x ∈ T | i ∈ κ ∧ x ∈ R ∧ ∃ j ∈ i, rd_entry0_sat_l(j,x,W)⟫ using J
  exact ⟨G,fun i x => (law i x).trans ⟨fun h => h.2.2,fun h =>
    ⟨(un i).mpr (.inl h.1),(un x).mpr (.inr h.2.1),h⟩⟩⟩

include real ok small parts in
theorem gh_pc_union_prefixes (pref : GhUnionPrefixes (M := M) κ R W G)
    (ik : M.mem i κ) : GhPointclass Z w R θ (fun x => Rd_entry_d i x G) := by
  have pc := gh_pc_union Z real (small i ik) (W := W) fun j ji =>
    gh_pc_index_level Z real parts (ok.transitive i ik j ji)
  refine gh_pc_congr Z pc fun x xf => ?_
  have xr := (real.2 x).mpr (fn0_function_l K xf)
  exact ((pref i x).trans ((and_iff_right ik).trans (and_iff_right xr))).symm

include ok union ultra tails in
theorem gh_union_is_vote (pref : GhUnionPrefixes (M := M) κ R W G) :
    GhOrdinalVote (M := M) R V G A := by
  intro x
  refine (union x).trans (and_congr_right fun xr => ⟨?_,?_⟩)
  · rintro ⟨j,jk,jx⟩
    obtain ⟨B,bv,high⟩ := tails j jk
    exact ⟨B,bv,fun i ib => (pref i x).mpr ⟨ultra.1.1 B bv i ib,xr,j,high i ib,jx⟩⟩
  rintro ⟨B,bv,hit⟩
  obtain ⟨i,ib⟩ := ultra.2.1 B bv
  obtain ⟨ik,_,j,ji,jx⟩ := (pref i x).mp (hit i ib)
  exact ⟨j,ok.transitive i ik j ji,jx⟩

#print axioms gh_union_prefixes
#print axioms gh_pc_union_prefixes
#print axioms gh_union_is_vote
end UltimateL.Intro.RankMarker
