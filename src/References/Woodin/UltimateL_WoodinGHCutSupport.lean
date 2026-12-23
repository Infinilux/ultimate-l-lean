import UltimateL_WoodinGHCutFrameRank
import UltimateL_WoodinGHCutSource

/-! The ordinal parameter determines the rank and the full assignment
space. Only the latter has to be present at the regular cut. -/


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

def GhCutSupport (Y U w q : M.Domain) : Prop :=
  ∃ α z p t X E, Oc_pair_d J α z t ∧ Oc_pair_d J t p q ∧
    M.mem X Y ∧ Vr_d Y α X ∧ GhRelativeAssignments Z Y w X E ∧ M.mem E U

theorem gh_cut_space_iff (ty : M.TransitiveSet Y)
    (frame : GhCutFrame Z Y w q x α X E) : GhCutSupport Z Y U w q ↔ M.mem E U := by
  obtain ⟨z,p,t,_,_,_,_,_,xy,_,_,_,h,k,rank,_,_,_,_,assign,_⟩ := frame
  have pair := gh_pair_cert_ambient Z h
  have code := gh_pair_cert_ambient Z k
  refine ⟨?_,fun eu => ⟨α,z,p,t,X,E,pair,code,xy,rank,assign,eu⟩⟩
  rintro ⟨b,_,_,u,B,D,h',k',by',rank',ds,du⟩
  obtain ⟨rfl,_⟩ := oc_pair_injective_l J Z code k'
  obtain ⟨rfl,_⟩ := oc_pair_injective_l J Z pair h'
  have eq := rank.unique_l Z ty xy by' rank'
  subst B
  exact (gh_assignments_unique Z assign ds ty).symm ▸ du

include real wk reg ar seed ju in
theorem gh_cut_transfer (ty : M.TransitiveSet Y) (ry : Rd_closed_d Y)
    (uy : M.MemberSubset U Y) (hit : GhFixedHit (M:=M) Y q x)
    (supp : GhCutSupport Z Y U w q) :
    M.mem q κ ∧ GhFixedHit (M:=M) U q x := by
  have wu := ja_ordinal_subset_l P₀ seed.transitive ju.1 ju.2 w wk
  obtain ⟨α,X,E,h⟩ := (gh_cut_frames Z ty ry real.1 (uy w wu)).mp hit
  have eu := (gh_cut_space_iff Z ty h).mp supp
  have saved := h
  obtain ⟨_,_,_,_,_,_,_,_,xy,_,_,_,_,_,_,_,_,_,_,assign,_⟩ := h
  have xu := gh_cut_source Z real.1 ty ry (uy w wu) xy assign.1 assign.2
    (plain_jensen_limit_rud Z reg.isLimitOrdinal ju) eu
  obtain ⟨_,qk,_,fixed⟩ := gh_cut_frame_down Z real wk reg ar seed ju ty uy saved xu eu
  exact ⟨qk,fixed⟩

#print axioms gh_cut_space_iff
#print axioms gh_cut_transfer
end UltimateL.Intro.RankMarker
