import UltimateL_WoodinGHHfHeight
import UltimateL_WoodinGHNativeJensenReadyAboveOmega
import UltimateL_WoodinGHMoveLocal
import UltimateL_WoodinGHSteelTrangRealHull
import UltimateL_WoodinGHCountableRootDecoder

/-!
At height ω+1 a Jensen limit over all the reals has the full rank
and the full assignment space. Coding the graph of an assignment as
an ω-indexed list of subsets of HF avoids any assumption that the
original generator belongs to a smaller model.
-/
namespace UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive Pmax LargeCardinal Stationary
open UltimateL.Sealing UltimateL.Sealing.Levy
open UltimateL.Intro.RankMarker

open UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Measure FilterZF
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "P₀" => ZF.models_kpi_l Z

variable {w R κ A S U Y α X B D F V i T C E q x b : M.Domain}
variable (real : Baire_d J w R) (lb : M.IsLimitOrdinal b)
    (tr : M.TransitiveSet S) (lev : Ja_d (M:=M) S b Y)
    (wb : M.mem w b) (rY : M.mem R Y) (xy : M.mem X Y) (rel : Vr_d Y α X)
    (suc : M.SuccessorOf α w)

include real lb tr lev wb rY xy rel suc in
theorem gh_hf_full_rank (ty : M.TransitiveSet Y) {W} (tw : M.TransitiveSet W)
    (yw : M.MemberSubset Y W) : Vr_d W α X := by
  apply (gh_rank_persists_iff ty tw yw xy rel).mpr
  obtain ⟨V,rv⟩ := ZF.v_exists_l J Z (real.1.isOrdinal K)
  intro H ax t _ sub
  have av := gh_hf_elements Z real.1 ty xy rel
    (fun i ia => ((suc i).mp ia).imp_right (Z.1.eq_of_same_members i w)) rv H ax
  exact rel.subset_mem_l ty xy ax
    (gh_hf_powers Z real lb tr lev wb rY rv (fun i h => av i (sub i h))) sub

include real lb tr lev wb rY xy rel suc in
theorem gh_hf_all_assignments (ty : M.TransitiveSet Y)
    (space : GhRelativeAssignments Z Y w X E) : M.IsFunctionSpace J E w X := by
  intro f
  refine ⟨fun h => (space.2 f (ty E space.1 f h)).mp h,fun ff => ?_⟩
  have wy := ja_ordinal_subset_l P₀ tr lev.1 lev.2 w wb
  obtain ⟨P,py,prod⟩ := gh_club_product Z (plain_jensen_limit_rud Z lb lev) wy xy
  obtainₛ H,raw := ⟪p ∈ P | GhPackEntry(w,X,f,p)⟫
  have code (p) : M.mem p H ↔ GhPackEntry (M:=M) w X f p := by
    refine (raw p).trans ⟨And.right,fun h => ⟨?_,h⟩⟩
    obtain ⟨i,iw,v,vx,pair,_⟩ := h
    exact (prod p).mpr ⟨i,iw,v,vx,pair⟩
  obtain ⟨V,rv⟩ := ZF.v_exists_l J Z (real.1.isOrdinal K)
  have hv : M.MemberSubset H V := by
    intro p ph
    obtain ⟨i,iw,v,_,pair,y,yx,_,vy⟩ := (code p).mp ph
    exact ZF.v_kpair_mem_l Z (real.1.isLimitOrdinal K) rv (ZF.v_ordinal_mem_l J Z rv iw)
      (gh_hf_elements Z real.1 ty xy rel
        (fun i ia => ((suc i).mp ia).imp_right (Z.1.eq_of_same_members i w)) rv y yx v vy) pair
  have hy := gh_hf_powers Z real lb tr lev wb rY rv hv
  exact (space.2 f (gh_pack_unpack Z (rel.transitive_l ty xy) lb tr lev wy xy py prod
    ff code hy)).mpr ff

#print axioms gh_hf_full_rank
#print axioms gh_hf_all_assignments
end UltimateL.Intro.WeakCollapse.OrdinaryMeasures
