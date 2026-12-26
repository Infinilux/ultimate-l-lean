import UltimateL_WoodinGHLarsonExactNumbered
import UltimateL_WoodinGHLarsonAtlasProjection

/-! The exact §9.3 payoff, not a soundness-only substitute, can be fed
to the ordinal game and the verified projection theorem. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

include Z in
theorem gh_larson_exact_output_projection
    {w X Hs O Runs S Exact P Q B τ E R θ κ : M.Domain}
    (code : GhLarsonStrongCodeOutput Z w X Hs O Runs S P Q B τ E)
    (real : Baire_d J w R) (inf : M.IsInfiniteCardinal J w κ)
    (det : GhOrdinalDeterminacy Z w R θ)
    (lt : M.mem X θ) (sub : M.MemberSubset X κ)
    (ne : ∃ x, Fn0_d w w x ∧ M.mem x E)
    (spec : ∀ y, M.mem y Exact ↔ M.mem y Runs ∧ GhLarsonExactRun w P Q B τ E y)
    (noII : ¬ ∃ σ, GhOrdinalWin (M:=M) false w X Hs O Runs Exact σ) :
    GhOrdinaryProjection Z w κ E := by
  have nz : ∃ a, M.mem a X := by
    obtain ⟨x,xf,xe⟩ := ne
    obtain ⟨F,g,_⟩ := (code.exact x xf).mp xe
    obtain ⟨p,pf⟩ := g.2.2.1
    exact ⟨p,g.2.1 p pf⟩
  refine gh_larson_9_4_of_strong_ordinal_code Z (L:=Q) real inf det lt nz sub
    code.legal code.histories code.plays code.parity code.denseRows code.digitBound ?_ ?_ ?_ noII
  · intro x xf xe
    obtain ⟨F,g,v⟩ := (code.exact x xf).mp xe
    have wider := gh_larson_filter_widen sub (fun a => (code.legal a).mpr) (P:=P) (Q:=Q) (B:=B) (G:=F)
    exact ⟨F,wider.mp g,v⟩
  · intro y ys
    exact ((spec y).mp ys).1
  · intro y ys
    exact ((spec y).mp ys).2.2

#print axioms gh_larson_exact_output_projection
end UltimateL.Intro.RankMarker
