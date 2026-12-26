import UltimateL_WoodinGHClubPatterns
import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureOrdinalTower

/-! # Images of ordinal assignments

A finite row and a full row may have different source spaces. Restriction
need only carry the long assignments on a club to short assignments on
the same club. Maximality recovers the converse without a choice of
extensions for individual short assignments. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {ω κ X Y f V : M.Domain}

set_predicate GhClubImage / ghClubImage_m (κ X Y f V) in M :=
  ⟪∀ A, A ∈ V ↔ A ⊆ Y ∧ ∃ C, Oc_club_d(κ,C) ∧
    ∀ a ∈ X, GhInside(a,C) → ∀ b, rd_entry0_sat_l(a,b,f) → b ∈ A⟫

variable (hw : M.IsOmega ω) (wk : M.mem ω κ) (reg : M.IsRegularCardinal J κ)
    (rich : ∀ C, Oc_club_d (M := M) κ C → ∃ a, M.mem a X ∧ GhInside a C)
    (part : GhPartition (M := M) κ X) (fn : Fn0_d X Y f)

include hw wk reg rich part fn in
theorem gh_image_measure :
    ∃ V, GhClubImage (M := M) κ X Y f V ∧ Maximal_d (ℳ := M) Y V ∧ Ed_complete_d κ Y V := by
  obtain ⟨U,law⟩ := gh_club_measure_exists Z κ X
  have ultra := gh_club_maximal Z hw wk reg rich part law
  obtain ⟨V,push,uv⟩ := ed_push_measure_l Z ultra fn
  refine ⟨V,fun A => ⟨?_,?_⟩,uv,ed_push_complete_l Z ultra.1 fn push
    (gh_club_complete Z hw wk reg rich part law)⟩
  · intro av
    obtain ⟨ay,B,bu,pull⟩ := (push A).mp av
    obtain ⟨_,C,hc,onC⟩ := (law B).mp bu
    refine ⟨ay,C,hc,?_⟩
    intro a ha g b ab
    obtain ⟨_,d,da,ad⟩ := (pull a).mp (onC a ha g)
    exact ((fn0_function_l K fn).1.2 _ _ _ ad ab) ▸ da
  · rintro ⟨ay,C,hc,onC⟩
    obtain ⟨B,pull⟩ := ed_pull_l Z X f A
    refine (push A).mpr ⟨ay,B,(law B).mpr ⟨fun a ha => ((pull a).mp ha).1,C,hc,?_⟩,pull⟩
    intro a ha g
    obtain ⟨b,_,ab⟩ := fn.2.1 a ha
    exact (pull a).mpr ⟨ha,b,onC a ha g b ab,ab⟩

include hw wk reg rich fn in
theorem gh_image_nonprincipal (image : GhClubImage (M := M) κ X Y f V)
    (escape : ∀ b, M.mem b Y → ∃ D, Oc_club_d κ D ∧
      ∀ a, M.mem a X → GhInside a D → ¬ Rd_entry_d a b f) :
    Ed_nonprincipal_d (M := M) V := by
  intro b S sing sv
  obtain ⟨sy,C,hc,hit⟩ := (image S).mp sv
  obtain ⟨D,hd,miss⟩ := escape b (sy b ((sing b).mpr rfl))
  obtain ⟨E,he,both⟩ := oc_inter_club_l J Z hw wk reg hc hd
  obtain ⟨a,ha,g⟩ := rich E he
  obtain ⟨y,_,ay⟩ := fn.2.1 a ha
  have eq := (sing y).mp (hit a ha (g.mono fun z hz => ((both z).mp hz).1) y ay)
  exact miss a ha (g.mono fun z hz => ((both z).mp hz).2) (eq ▸ ay)

include Z fn in
theorem gh_image_projects {L B t U n m p : M.Domain}
    (nm : M.MemberSubset n m)
    (short : Rq_words_d n p B) (long : Rq_words_d m p Y)
    (left : GhClubImage (M := M) κ L B t U) (right : GhClubImage (M := M) κ X Y f V)
    (u : Maximal_d (ℳ := M) B U) (v : Maximal_d (ℳ := M) Y V)
    (restrict : ∀ C, Oc_club_d κ C → ∀ a, M.mem a X → GhInside a C →
      ∀ b, Rd_entry_d a b f → ∃ l r, M.mem l L ∧ GhInside l C ∧
        Rd_entry_d l r t ∧ M.mem r B ∧ M.MemberSubset r b) :
    Rq_project_at_d p n m U V := by
  have s := (rq_words_l Z).mp short
  have h := (rq_words_l Z).mp long
  obtain ⟨π,funπ,read⟩ := rq_prefix_map_l Z nm s h
  obtain ⟨U',push,ultra⟩ := ed_push_measure_l Z v funπ
  have sub : M.MemberSubset U U' := by
    intro A ha
    obtain ⟨ab,C,hc,onC⟩ := (left A).mp ha
    obtain ⟨D,pull⟩ := ed_pull_l Z Y π A
    refine (push A).mpr ⟨ab,D,(right D).mpr ⟨fun b hb => ((pull b).mp hb).1,C,hc,?_⟩,pull⟩
    intro a ha' ac b af
    obtain ⟨l,r,hl,lc,lr,rb,le⟩ := restrict C hc a ha' ac b af
    have by' : M.mem b Y := by
      have ff : Fn0_d X Y f := fn
      exact (ff.bound_l af).2
    exact (pull b).mpr ⟨by',r,onC l hl lc r lr,(read b r).mpr ⟨by',rb,le⟩⟩
  have rev := u.2.2 U' ultra.1 ultra.2.1 sub
  obtain rfl := Z.1.eq_of_same_members U U' fun A => ⟨sub A,rev A⟩
  exact (rq_project_iff_push_l Z s h u.1 read).mpr push

#print axioms gh_image_measure
#print axioms gh_image_nonprincipal
#print axioms gh_image_projects
end UltimateL.Intro.RankMarker
