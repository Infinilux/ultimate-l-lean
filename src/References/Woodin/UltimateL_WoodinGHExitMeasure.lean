import UltimateL_WoodinGHExitSup

/-! Push the fine Martin measure to the first uncountable exit. Every final segment belongs to the resulting countably complete ultrafilter. -/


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

set_predicate GhFinalSegments / ghFinalSegments_m (κ V) in M :=
  ⟪∀ i ∈ κ, ∃ B ∈ V, ∀ b ∈ B, i ∈ b⟫

include real ad dc th ok small bad wk in
set_option maxHeartbeats 1600000 in
theorem gh_martin_at_exit :
    ∃ V, Maximal_d (ℳ := M) κ V ∧ FilterZF.Cc_d w κ V ∧
      Od_d V ∧ GhFinalSegments (M := M) κ V := by
  obtain ⟨_,kt,_⟩ := gh_exit_package Z real ad dc th ok small bad
  have hit : ∃ F, M.IsSetFunctionFromTo J F R κ ∧ M.IsSetSurjectiveOnto J F R κ :=
    Classical.byContradiction fun no => th.2.2 κ kt ⟨⟨w,wk⟩,no⟩
  obtain ⟨F,rank,onto⟩ := hit
  obtain ⟨D,U,_,_,_,ultra,cc,fine,H,hu,count⟩ := gh_martin_od Z real ad dc
  obtain ⟨g,gf,choose⟩ := gh_rank_bound_map Z ok ⟨w,wk⟩ F D
  obtain ⟨V,push,maxV⟩ := ed_push_measure_l Z ultra gf
  have cv := gh_push_cc Z push gf cc
  refine ⟨V,maxV,cv,gh_kunen_od Z real maxV cv ad dc th kt,?_⟩
  intro i ik
  obtain ⟨x,xr,xi⟩ := onto i ik
  obtain ⟨L,lu,xl⟩ := fine x xr
  obtain ⟨T,tu,tl,tc⟩ := ultra.1.2.2.2 L H lu hu
  obtainₛ B,tail := ⟪b ∈ κ | i ∈ b⟫
  obtain ⟨Y,law⟩ := ed_pull_l Z D g B
  refine ⟨B,(push B).mpr ⟨fun b m => ((tail b).mp m).1,Y,
    ultra.1.2.2.1 T Y tu ?_ (fun S sy => ((law S).mp sy).1),law⟩,
    fun b m => ((tail b).mp m).2⟩
  intro S st
  have sd := ultra.1.1 T tu S st
  obtain ⟨sr,sz⟩ := count S (tc S st)
  obtain ⟨b,bk,sb⟩ := gf.2.1 S sd
  have bound := choose S b sb (gh_exit_bounds_ranks Z real ad dc th ok small bad wk rank sr sz)
  exact (law S).mpr ⟨sd,b,(tail b).mpr ⟨bk,bound x (xl S (tl S st)) i xi⟩,sb⟩

include Z in
theorem gh_tail_nonprincipal (ultra : Maximal_d (ℳ := M) κ V)
    (tails : GhFinalSegments (M := M) κ V) : Ed_nonprincipal_d (M := M) V := by
  intro i X sing xv
  obtain ⟨b,bx⟩ := ultra.2.1 X xv
  have ik := ultra.1.1 X xv b bx
  obtain ⟨Y,yv,high⟩ := tails b ik
  obtain ⟨L,lv,lx,ly⟩ := ultra.1.2.2.2 X Y xv yv
  obtain ⟨j,jl⟩ := ultra.2.1 L lv
  obtain rfl := (sing b).mp bx
  obtain rfl := (sing j).mp (lx j jl)
  exact KP.mem_irrefl_d K _ (high _ (ly _ jl))

#print axioms gh_martin_at_exit
#print axioms gh_tail_nonprincipal
end UltimateL.Intro.RankMarker
