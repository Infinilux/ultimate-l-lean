import UltimateL_WoodinGHVoteLetters

/-! Transport a vote on an ordinal to the exact word vote, retaining its individual real slices. -/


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

variable (ultra : Maximal_d (ℳ := M) κ V) (cc : FilterZF.Cc_d w κ V)
    (tails : GhFinalSegments (M := M) κ V)
    (inj : M.IsSetInjectionFromTo J L κ X)
    (cols : ∀ i, M.mem i κ → GhPointclass Z w R θ (fun x => Rd_entry_d i x G))

include Z ultra inj in
theorem gh_word_vote_iff (push : Ed_push_d (M := M) κ X V L U)
    (read : ∀ i d, Rd_entry_d i d L → (GhContainsWord (M := M) H d y ↔ Rd_entry_d i x G)) :
    GhVote (M := M) H y U ↔ ∃ B, M.mem B V ∧ ∀ i, M.mem i B → Rd_entry_d i x G := by
  constructor
  · rintro ⟨C,cu,yes⟩
    obtain ⟨_,B,bv,law⟩ := (push C).mp cu
    refine ⟨B,bv,?_⟩
    intro i ib
    obtain ⟨_,d,dc',id⟩ := (law i).mp ib
    exact (read i d id).mp (yes d dc')
  rintro ⟨B,bv,yes⟩
  obtainₛ C,c := ⟪d ∈ X | GhContainsWord(H,d,y)⟫
  obtain ⟨T,law⟩ := ed_pull_l Z κ L C
  refine ⟨C,(push C).mpr ⟨fun d h => ((c d).mp h).1,T,
    ultra.1.2.2.1 B T bv ?_ (fun i it => ((law i).mp it).1),law⟩,
    fun d h => ((c d).mp h).2⟩
  intro i ib
  have ik := ultra.1.1 B bv i ib
  obtain ⟨d,dx,id⟩ := inj.1.2.2 i ik
  exact (law i).mpr ⟨ik,d,(c d).mpr ⟨dx,(read i d id).mpr (yes i ib)⟩,id⟩

theorem gh_letter_slice (map : Map (M := M) w R f)
    (law : ∀ x y, M.mem x R → Rd_entry_d x y f →
      (GhContainsWord (M := M) H d y ↔ Rd_entry_d i x G))
    (col : GhIndexCell (M := M) R G i Y) : GhWordSlice (M := M) R H f d Y := by
  intro x
  refine (col x).trans (and_congr_right fun xr => ⟨?_,?_⟩)
  · intro ix
    obtain ⟨y,_,xy⟩ := map.1.2.1 x xr
    obtain ⟨B,yb,db⟩ := (law x y xr xy).mpr ix
    exact ⟨y,B,xy,yb,db⟩
  rintro ⟨y,B,xy,yb,db⟩
  exact (law x y xr xy).mp ⟨B,yb,db⟩

include real ad dc th ultra cc cols in
set_option maxHeartbeats 1800000 in
theorem gh_ordinal_to_actual (kt : M.mem κ θ) (chart : GhPointwiseChart Z w R θ κ D T)
    (votes : GhOrdinalVote (M := M) R V G A) :
    ∃ H X U f L, GhPointwiseChart Z w R θ κ D H ∧ GhActualVote (M := M) w R κ H A X U f ∧
      M.IsSetInjectionFromTo J L κ X ∧ M.IsSetSurjectiveOnto J L κ X ∧
      Ed_push_d (M := M) κ X V L U ∧
      ∀ i d Y, Rd_entry_d i d L → GhIndexCell (M := M) R G i Y → GhWordSlice (M := M) R H f d Y := by
  obtain ⟨n,X,L,nw,xs,h,onto⟩ := gh_one_letter_map Z real.1 κ
  obtain ⟨H,f,ch,map,law⟩ := gh_attach_ordinal_rows Z real ad dc th h cols chart
    (gh_words_inside Z chart.1 nw xs)
  have lf := fn0_of_function_l K h.1
  obtain ⟨U,push,um⟩ := ed_push_measure_l Z ultra lf
  have uc := gh_push_cc Z push lf cc
  refine ⟨H,X,U,f,L,ch,⟨⟨n,nw,xs⟩,um,uc,gh_kunen_words Z real th kt nw xs ad dc um uc,map,?_⟩,
    h,onto,push,fun i d _ id => gh_letter_slice map (fun x y xr xy => law x y xr xy i d id)⟩
  intro x xr y _ xy
  exact ((votes x).trans (and_iff_right xr)).trans
    (gh_word_vote_iff Z ultra h push (law x y xr xy)).symm

#print axioms gh_word_vote_iff
#print axioms gh_letter_slice
#print axioms gh_ordinal_to_actual
end UltimateL.Intro.RankMarker
