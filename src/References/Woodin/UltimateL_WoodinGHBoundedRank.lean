import UltimateL_WoodinGHFirstUnion
import UltimateL_WoodinGHPresentedNorm

/-! A rank with individually presented fibers has a presented comparison whenever the required bounded unions are available. -/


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
variable {δ ν ρ : M.Domain} (od' : M.IsOrdinal δ) (dk : M.mem δ κ)
    (closed : GhUnionClosed Z w R θ δ)
    (fiber : ∀ i, M.mem i δ → GhPointclass Z w R θ (fun x => Rd_entry_d x i F))

include real ad dc th od' closed fiber in
set_option maxHeartbeats 1900000 in
theorem gh_norm_of_small_fibers
    (prior : ∀ i, M.mem i δ → GhUnionClosed Z w R θ i)
    (fn : M.IsSetFunctionFromTo J F R δ)
    (onto : ∀ i, M.mem i δ → ∃ x, M.mem x R ∧ Rd_entry_d x i F) :
    GhPresentedNorm Z w R θ δ := by
  obtain ⟨l,r,coord,spl⟩ := gh_coordinates_split Z real
  obtainₛ V,un := ⟪δ ∪ R⟫
  obtainₛ W,_rel,read := ⟪j,p ∈ V | GhCompareCell(w,R,δ,F,j,p)⟫ using J
  have eq j (jd : M.mem j δ) p (pr : M.mem p R) :
      Rd_entry_d j p W ↔ GhCompareCell Z w R δ F j p :=
    (read j p).trans ((and_iff_right ((un _).mpr (.inl jd))).trans
      (and_iff_right ((un _).mpr (.inr pr))))
  have each j (jd : M.mem j δ) : GhPointclass Z w R θ (fun p => Rd_entry_d j p W) :=
    gh_pc_congr Z (gh_pc_compare_cell Z real ad dc th coord spl od' fn od'
      (fun _ h => h) prior fiber jd)
      (fun p pf => (eq j jd p ((real.2 _).mpr (fn0_function_l K pf))).symm)
  obtain ⟨Y,yes,rows⟩ := gh_pc_union Z real closed each
  refine ⟨F,Y,fn,onto,yes,?_⟩
  intro p pr x xr y yr pair
  refine (rows p (fn0_of_function_l K ((real.2 p).mp pr))).trans ⟨?_,?_⟩
  · rintro ⟨j,jd,jp⟩
    obtain ⟨_,_,_,_,k,xj,d,dt,yd,jlt⟩ := (eq j jd p pr).mp jp
    obtain ⟨rfl,rfl⟩ := gh_split_eq Z real.1 pair k
    exact ⟨j,jd,xj,d,dt,yd,jlt⟩
  rintro ⟨j,jd,xj,k,kt,yk,lt⟩
  exact ⟨j,jd,(eq j jd p pr).mpr ⟨x,xr,y,yr,pair,xj,k,kt,yk,lt⟩⟩

include real closed fiber in
theorem gh_pc_in_segment :
    GhPointclass Z w R θ (fun x => ∃ j, M.mem j δ ∧ Rd_entry_d x j F) := by
  obtainₛ V,un := ⟪δ ∪ R⟫
  obtainₛ W,_rel,read := ⟪j,x ∈ V | rd_entry0_sat_l(x,j,F)⟫ using J
  have eq j (jd : M.mem j δ) x (xf : Fn0_d w w x) :
      Rd_entry_d j x W ↔ Rd_entry_d x j F :=
    (read j x).trans ((and_iff_right ((un _).mpr (.inl jd))).trans
      (and_iff_right ((un _).mpr (.inr ((real.2 _).mpr (fn0_function_l K xf))))))
  apply gh_pc_congr Z (gh_pc_union Z real closed (W := W)
    fun j jd => gh_pc_congr Z (fiber j jd) (fun x xf => (eq j jd x xf).symm))
  intro x xf
  exact ⟨fun ⟨j,h,r⟩ => ⟨j,h,(eq j h x xf).mp r⟩,
    fun ⟨j,h,r⟩ => ⟨j,h,(eq j h x xf).mpr r⟩⟩

#print axioms gh_norm_of_small_fibers
#print axioms gh_pc_in_segment
end UltimateL.Intro.RankMarker
