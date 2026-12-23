import UltimateL_WoodinGHVoteQuantifier

/-! The quantifier failure is attached to the reduction of the original
solution. On a large set of words no witness is ordinal definable
from the word and a prescribed parameter. The large set may depend
on the parameter. -/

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

def GhEscapingQuery (E U R G f : M.Domain) (qs : List GhRealQuery) : Prop :=
  ∃ k, ∃ p : Rt_form_m (k+1), (⟨k,p⟩ : GhRealQuery) ∈ qs ∧
    ∃ v : Fin k → M.Domain, (∀ i, M.mem (v i) R) ∧
    (∀ y, M.mem y R → ¬ Rt_truth_d E R p (Fin.cases y v)) ∧
    ∀ a, ∃ B, M.mem B U ∧ ∀ d, M.mem d B → ∀ Y, GhWordSlice (M := M) R G f d Y →
      (∃ y, M.mem y R ∧ Rt_truth_d Y R p (Fin.cases y v)) ∧
      ∀ y, M.mem y R → Rt_truth_d Y R p (Fin.cases y v) →
        ∀ t, KPair_d M t a d → ¬ Ob_d t y

include real dc in
set_option maxHeartbeats 1600000 in
theorem gh_spurious_escape (u : Maximal_d (ℳ := M) X U) (cc : FilterZF.Cc_d w X U)
    {qs} (bad : GhSpuriousQuery (M := M) E U R G f qs) :
    GhEscapingQuery (M := M) E U R G f qs := by
  obtain ⟨k,p,hp,v,vr,absent,miss,A,au,hit⟩ := bad
  obtain ⟨W,read⟩ := gh_slice_relation Z A R G f p v
  have fail : ¬ GhPartialSelector Z U A R W := by
    rintro ⟨B,h,bu,_,fn,sel⟩
    obtain ⟨y,yr,yes⟩ := gh_slice_pick_of_selector Z real dc u cc p v (R := R) (G := G) (f := f)
      ⟨B,h,bu,fn,fun d db => by
        obtain ⟨y,dy,yr,wit⟩ := sel d db
        exact ⟨y,dy,yr,((read d y).mp wit).2.2⟩⟩
    exact miss y yr yes
  refine ⟨k,p,hp,v,vr,absent,?_⟩
  intro a
  obtain ⟨B,bu,ba,none⟩ := gh_escape_local Z u au fail a
  refine ⟨B,bu,?_⟩
  intro d db Y sl
  refine ⟨hit d Y (ba d db) sl,?_⟩
  intro y yr yes t pair ob
  apply none d db
  refine ⟨y,yr,(read d y).mpr ⟨ba d db,yr,?_⟩,t,pair,ob⟩
  intro T st
  obtain rfl := gh_word_slice_unique Z sl st
  exact yes

include real dc in
set_option maxHeartbeats 1500000 in
theorem gh_escape_of_missed_solution {k} (p : Rt_form_m k) (v : Fin k → M.Domain)
    (vr : ∀ i, M.mem (v i) R) (yes : Rt_truth_d E R p v)
    (miss : ∀ Y, Rt_truth_d Y R p v → ¬ GhPresented Z w R θ Y)
    (u : Maximal_d (ℳ := M) X U) (cc : FilterZF.Cc_d w X U)
    (map : Map (M := M) w R f)
    (red : ∀ x, M.mem x R → ∀ y, M.mem y R → Rd_entry_d x y f →
      (M.mem x E ↔ GhVote (M := M) G y U))
    (pres : GhSliceLarge (M := M) U R G f (GhPresented Z w R θ)) :
    GhEscapingQuery (M := M) E U R G f (ghRealQueries p) := by
  apply gh_spurious_escape Z real dc u cc
  apply Classical.byContradiction
  intro none
  have large := (gh_vote_without_spurious Z u map red p none v vr).mp yes
  obtain ⟨_,Y,_,_,sol,good⟩ := gh_slice_witness Z u ((gh_slice_and u).mpr ⟨large,pres⟩)
  exact miss Y sol good

#print axioms gh_spurious_escape
#print axioms gh_escape_of_missed_solution
end UltimateL.Intro.RankMarker
