import UltimateL_WoodinGHHfRank
import UltimateL_WoodinGHCutTransfer

/-! The height test reads only the ordinal parameter. It is independent
of any choice of certificate for the hit or of the assignment space. -/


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

set_predicate GhHfHeight / ghHfHeight_m (w q) in M using J, K :=
  ⟪∃ α z p t, oc_pair_sat_l(α,z,t) ∧ oc_pair_sat_l(t,p,q) ∧
    Formula.satisfies_isSuccessor_iff(α,w)⟫

theorem gh_hf_height (frame : GhCutFrame Z Y w q x α X E) :
    GhHfHeight Z w q ↔ M.SuccessorOf α w := by
  obtain ⟨z,p,t,_,_,_,_,_,_,_,_,_,h,k,_⟩ := frame
  have pair := gh_pair_cert_ambient Z h
  have code := gh_pair_cert_ambient Z k
  refine ⟨?_,fun suc => ⟨α,z,p,t,pair,code,suc⟩⟩
  rintro ⟨b,_,_,v,h',k',suc⟩
  obtain ⟨rfl,_⟩ := oc_pair_injective_l J Z code k'
  obtain ⟨rfl,_⟩ := oc_pair_injective_l J Z pair h'
  exact suc

include real wk reg ar seed ju in
theorem gh_hf_transfer (ty : M.TransitiveSet Y) (ry : Rd_closed_d Y)
    (uy : M.MemberSubset U Y) (hit : GhFixedHit (M:=M) Y q x)
    (height : GhHfHeight Z w q) :
    GhCutSupport Z Y U w q ∧ M.mem q κ ∧ GhFixedHit (M:=M) U q x := by
  have wu := ja_ordinal_subset_l P₀ seed.transitive ju.1 ju.2 w wk
  obtain ⟨α,X,E,h⟩ := (gh_cut_frames Z ty ry real.1 (uy w wu)).mp hit
  obtain ⟨_,eu,qk,low⟩ := gh_hf_frame Z real wk reg ar seed ju ty ry uy h
    ((gh_hf_height Z h).mp height)
  exact ⟨(gh_cut_space_iff Z ty h).mpr eu,qk,low⟩

include real ar seed ju ad dc th idx ok small bad pA xr in
theorem gh_hf_exit (ty : M.TransitiveSet Y) (ry : Rd_closed_d Y)
    (uy : M.MemberSubset U Y) (hit : GhFixedHit (M:=M) Y q x)
    (height : GhHfHeight Z w q) : GhDecoderWitness Z w R θ (fun i => [x,f,g].get i) := by
  have reg := gh_exit_regular Z real ad dc th ok small bad
  have wk := gh_exit_uncountable Z real ad dc th ok bad
  have wu := ja_ordinal_subset_l P₀ seed.transitive ju.1 ju.2 w wk
  obtain ⟨α,X,E,h⟩ := (gh_cut_frames Z ty ry real.1 (uy w wu)).mp hit
  obtain ⟨xu,eu,_⟩ := gh_hf_frame Z real wk reg ar seed ju ty ry uy h ((gh_hf_height Z h).mp height)
  exact gh_cut_frame_exit Z real ar seed ju ad dc th idx ok small bad pA xr ty uy h xu eu

#print axioms gh_hf_height
#print axioms gh_hf_transfer
#print axioms gh_hf_exit
end UltimateL.Intro.RankMarker
