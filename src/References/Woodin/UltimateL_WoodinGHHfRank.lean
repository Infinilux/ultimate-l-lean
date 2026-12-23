import UltimateL_WoodinGHHfStage
import UltimateL_WoodinGHPackSuccessor
import UltimateL_WoodinGHRealHitHeight

/-! A real hit at omega plus one needs no rank or assignment support
hypothesis. With a new set of reals this is also the only possible
height, by the obstruction in RealHitHeight. -/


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

variable {D L P W V β f g y u l m d : M.Domain}

include real wk reg ar seed ju in
theorem gh_hf_rank (ty : M.TransitiveSet Y) (uy : M.MemberSubset U Y)
    (xy : M.mem X Y) (rel : Vr_d Y α X) (small : ∀ i, M.mem i α → M.mem i w ∨ i = w) :
    M.mem X U := by
  obtain ⟨V,rv⟩ := ZF.v_exists_l J Z (real.1.isOrdinal K)
  obtain ⟨_,C,_,_,cu,_,_,cover⟩ := gh_hf_stage Z real wk reg seed ju rv
  exact (gh_rank_from_cover Z real wk reg ar seed ju ty uy xy rel cu
    (fun t tx => cover t (gh_hf_elements Z real.1 ty xy rel small rv t tx))).2

include real wk reg ar seed ju in
theorem gh_hf_frame (ty : M.TransitiveSet Y) (ry : Rd_closed_d Y) (uy : M.MemberSubset U Y)
    (frame : GhCutFrame Z Y w q x α X E) (suc : M.SuccessorOf α w) :
    M.mem X U ∧ M.mem E U ∧ M.mem q κ ∧ GhFixedHit (M:=M) U q x := by
  have xu : M.mem X U := by
    obtain ⟨_,_,_,_,_,_,_,_,xy,_,_,_,_,_,rel,_⟩ := frame
    apply gh_hf_rank Z real wk reg ar seed ju ty uy xy rel
    intro i ia
    exact ((suc i).mp ia).imp_right (Z.1.eq_of_same_members i w)
  exact ⟨xu,gh_pack_successor_hit Z real wk reg ar seed ju ty ry uy frame suc
    (real.1.isLimitOrdinal K) (fun _ => id) xu⟩

include real wk reg ar seed ju in
theorem gh_hf_rank_iff (ty : M.TransitiveSet Y) (ry : Rd_closed_d Y) (uy : M.MemberSubset U Y)
    (frame : GhCutFrame Z Y w q x α X E) (xr : M.mem x R)
    (hr : M.MemberSubset H R) (hy : M.mem H Y) (hu : ¬ M.mem H U) :
    M.mem X U ↔ M.SuccessorOf α w :=
  ⟨gh_low_hit_forces_omega_successor Z real ty ry frame xr hr hy hu
      (ja_transitive_l S P₀ seed.transitive ju.2),
    fun suc => (gh_hf_frame Z real wk reg ar seed ju ty ry uy frame suc).1⟩

#print axioms gh_hf_rank
#print axioms gh_hf_frame
#print axioms gh_hf_rank_iff
end UltimateL.Intro.RankMarker
