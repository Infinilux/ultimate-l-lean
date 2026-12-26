import UltimateL_WoodinGHCutFrameDescent
import UltimateL_WoodinGHCutAssignments

/-! At an uncountable-cofinality rank only X is needed, even for the very
same q. The assignment space of Y is recovered, not replaced. -/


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

variable {ν θ f g : M.Domain}

theorem gh_cut_frame_space (cf : M.IsCofinality J ν α) (wn : M.mem w ν)
    (wa : M.mem w α) (lim : M.IsLimitOrdinal α) (ty : M.TransitiveSet Y)
    (h : GhCutFrame Z Y w q x α X E) (lb : M.IsLimitOrdinal b)
    (tr : M.TransitiveSet S) (lev : Ja_d (M:=M) S b C) (xc : M.mem X C) : M.mem E C := by
  obtain ⟨_,_,_,_,_,_,_,_,xy,_,_,_,_,_,rank,_,_,_,_,assign,_⟩ := h
  exact gh_cut_assignments Z cf wn wa lim ty xy rank assign.1 assign.2 lb tr lev xc

include real wk reg ar seed ju in
theorem gh_cut_rank_hit (cf : M.IsCofinality J ν α) (wn : M.mem w ν)
    (wa : M.mem w α) (lim : M.IsLimitOrdinal α) (ty : M.TransitiveSet Y)
    (uy : M.MemberSubset U Y) (h : GhCutFrame Z Y w q x α X E) (xu : M.mem X U) :
    M.mem q κ ∧ GhFixedHit (M:=M) U q x ∧
      ∃ H, Oc_club_d κ H ∧ ∀ b, M.mem b H →
        ∀ T, Ja_d (M:=M) S b T → M.TransitiveSet T ∧ (∃ st : M.mem S T, GhReadyAt (M:=M) S T st) ∧
          M.mem q T ∧ M.mem x T ∧ GhFixedHit (M:=M) T q x ∧ GhNativeRootDecoder (M:=M) T x decode := by
  have eu := gh_cut_frame_space Z cf wn wa lim ty h reg.isLimitOrdinal seed.transitive ju xu
  obtain ⟨_,qk,_,hit⟩ := gh_cut_frame_down Z real wk reg ar seed ju ty uy h xu eu
  exact ⟨qk,hit,gh_club_fixed_hit Z real wk reg ar seed ju hit⟩

include real ar seed ju in
theorem gh_cut_rank_exit (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (idx : Kc_index_d J w f g) (ok : M.IsOrdinal κ)
    (small : ∀ i, M.mem i κ → GhUnionClosed Z w R θ i) (bad : ¬ GhUnionClosed Z w R θ κ)
    (pA : GhPresented Z w R θ A) (xr : M.mem x R)
    (cf : M.IsCofinality J ν α) (wn : M.mem w ν) (wa : M.mem w α) (lim : M.IsLimitOrdinal α)
    (ty : M.TransitiveSet Y) (uy : M.MemberSubset U Y)
    (h : GhCutFrame Z Y w q x α X E) (xu : M.mem X U) :
    GhDecoderWitness Z w R θ (fun i => [x,f,g].get i) := by
  have reg := gh_exit_regular Z real ad dc th ok small bad
  exact gh_cut_frame_exit Z real ar seed ju ad dc th idx ok small bad pA xr ty uy h xu
    (gh_cut_frame_space Z cf wn wa lim ty h reg.isLimitOrdinal seed.transitive ju xu)

#print axioms gh_cut_frame_space
#print axioms gh_cut_rank_hit
#print axioms gh_cut_rank_exit
end UltimateL.Intro.RankMarker
