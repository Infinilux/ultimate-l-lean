import UltimateL_WoodinGHLowLimitRank
import UltimateL_WoodinGHShortExit

/-! At every limit ordinal below the regular cut, pointwise containment
already gives the entire relative rank. There is no cofinality restriction. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative

variable {S κ B C T F X Y a b w : M.Domain}
local_alias "P₀" => ZF.models_kpi_l Z

variable {A R : M.Domain} (real : Baire_d J w R) (wk : M.mem w κ)
    (reg : M.IsRegularCardinal J κ) (ar : M.MemberSubset A R) (seed : Seed (M := M) A R S)


variable {U : M.Domain} (ju : Ja_d (M:=M) S κ U)

open Pmax
variable {G H i j t v n r s x e p q z α E : M.Domain}

variable {D m k c u y l : M.Domain}

variable {θ f g : M.Domain} (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (idx : Kc_index_d J w f g) (ok : M.IsOrdinal κ)
    (small : ∀ i, M.mem i κ → GhUnionClosed Z w R θ i) (bad : ¬ GhUnionClosed Z w R θ κ)
    (pA : GhPresented Z w R θ A) (xr : M.mem x R)

include real ar seed ju ad dc th idx ok small bad pA xr in
theorem gh_short_bound_exit (ty : M.TransitiveSet Y) (uy : M.MemberSubset U Y)
    (h : GhCutFrame Z Y w q x α X E) (bu : M.mem B U) (xb : M.MemberSubset X B) :
    GhDecoderWitness Z w R θ (fun i => [x,f,g].get i) := by
  have reg := gh_exit_regular Z real ad dc th ok small bad
  have wk := gh_exit_uncountable Z real ad dc th ok bad
  apply gh_short_exit Z real ar seed ju ad dc th idx ok small bad pA xr ty uy h
  obtain ⟨_,_,_,_,_,_,_,_,xy,_,_,_,_,_,rank,_⟩ := h
  exact (gh_rank_from_cover Z real wk reg ar seed ju ty uy xy rank bu xb).2

include real ar seed ju ad dc th idx ok small bad pA xr in
theorem gh_short_limit_exit (ty : M.TransitiveSet Y) (uy : M.MemberSubset U Y)
    (h : GhCutFrame Z Y w q x α X E) (ak : M.mem α κ) (lim : M.IsLimitOrdinal α)
    (inside : M.MemberSubset X U) :
    GhDecoderWitness Z w R θ (fun i => [x,f,g].get i) := by
  have reg := gh_exit_regular Z real ad dc th ok small bad
  have wk := gh_exit_uncountable Z real ad dc th ok bad
  apply gh_short_exit Z real ar seed ju ad dc th idx ok small bad pA xr ty uy h
  obtain ⟨_,_,_,_,_,_,_,_,xy,_,_,_,_,_,rank,_⟩ := h
  exact gh_limit_rank_at_cut Z real wk reg ar seed ju ty uy xy rank lim ak inside

#print axioms gh_short_bound_exit
#print axioms gh_short_limit_exit
end UltimateL.Intro.RankMarker
