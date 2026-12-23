import UltimateL_WoodinGHVoteTruth
import UltimateL_WoodinGHCommonTestBoundary

/-! A sufficient condition involving the columns of a fixed chart,
independent of the solution set. Neither a tree for that solution nor
a list of all measures is needed in the non-cover case. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded
variable {w R E X Y D U A B C L P Q G H T W N F S f g a b c n i j r x y z η θ : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
open Pmax InnerModel.Relative

def GhChartColumn (R G d Y : M.Domain) : Prop :=
  ∀ y, M.mem y Y ↔ M.mem y R ∧ ∃ B, Rd_entry_d (M := M) y B G ∧ M.mem d B

include real ad dc in
theorem gh_presented_slice {d : M.Domain} (th : Theta J R θ)
    (map : Map (M := M) w R f)
    (col : ∀ A, GhChartColumn (M := M) R G d A → GhPresented Z w R θ A)
    (sl : GhWordSlice (M := M) R G f d Y) : GhPresented Z w R θ Y := by
  obtainₛ A,read := ⟪y ∈ R | ∃ B, rd_entry0_sat_l(y,B,G) ∧ d ∈ B⟫
  obtain ⟨I,idx⟩ := ZF.fseq_space_exists_l J Z real.1 w
  have cf := (gh_continuous_iff_prefix_map Z real idx).mpr map
  apply gh_presented_preimage Z real ad dc th idx (col A read) cf
  intro x
  refine (sl x).trans (and_congr_right fun _ => ?_)
  constructor
  · rintro ⟨y,B,xy,yb,db⟩
    exact ⟨y,xy,(read y).mpr ⟨cf.1.output_mem_of_pairMember xy,B,yb,db⟩⟩
  · rintro ⟨y,xy,ya⟩
    obtain ⟨_,B,yb,db⟩ := (read y).mp ya
    exact ⟨y,B,xy,yb,db⟩

def GhChartTests (w R θ P : M.Domain) (qs : List GhRealQuery) : Prop :=
  ∃ D G, Fseq_space_d J w P D ∧ M.IsSetFunction J G ∧
    (∀ A, M.MemberSubset A D → ∃ y, M.mem y R ∧ Rd_entry_d y A G) ∧
    (∀ d, M.mem d D → ∀ A, GhChartColumn (M := M) R G d A → GhPresented Z w R θ A) ∧
    ∀ n U f, M.mem n w → GhPoolEntry (M := M) w P n U → Od_d U →
      Map (M := M) w R f → GhSliceChoice Z U R G f qs

include real ad dc in
set_option maxHeartbeats 1700000 in
theorem gh_solution_of_chart {k} (φ : Rt_form_m k)
    (v : Fin k → M.Domain) (vr : ∀ i, M.mem (v i) R)
    (th : Theta J R θ) (pt : M.mem P θ) (no : ¬ GhMeasureCover Z w R P)
    (tests : GhChartTests Z w R θ P (ghRealQueries φ))
    (er : M.MemberSubset E R) (yes : Rt_truth_d E R φ v) :
    ∃ Y, GhPresented Z w R θ Y ∧ Rt_truth_d Y R φ v := by
  obtain ⟨D,G,space,chart,cover,cols,choices⟩ := tests
  obtain ⟨n,U,f,nw,⟨X,xs,u,cc⟩,od,map,red⟩ :=
    gh_od_vote_reduction Z real ad dc chart cover space th pt no er
  have large := (gh_vote_truth Z real dc u cc map red φ
    (choices n U f nw ⟨X,xs,u,cc⟩ od map) v vr).mp yes
  obtain ⟨d,Y,dx,sl,pass⟩ := gh_slice_witness Z u large
  exact ⟨Y,gh_presented_slice Z real ad dc th map
    (cols d (gh_words_inside Z space nw xs d dx)) sl,pass⟩

#print axioms gh_presented_slice
#print axioms gh_solution_of_chart
end UltimateL.Intro.RankMarker
