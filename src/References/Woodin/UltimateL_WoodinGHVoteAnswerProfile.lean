import UltimateL_WoodinGHVoteReady

/-! Countable completeness stabilizes all hit tests in one internal
sequence. We apply it to the sets of answers and also to their
complements. The tests can depend on the query and on the tuple. -/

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

variable (u : Maximal_d (ℳ := M) X U) (cc : FilterZF.Cc_d w X U)

include Z u cc in
theorem gh_word_profile (V : M.Domain) :
    ∃ B, M.mem B U ∧ ∀ d e, M.mem d B → M.mem e B →
      ∀ i, M.mem i w → (Rd_entry_d d i V ↔ Rd_entry_d e i V) := by
  obtainₛ P,pow := ⟪𝒫(X)⟫
  obtainₛ (point) h,hf,law := ⟪i ∈ w ↦ C ∈ U | C ∈ U ∧ (
    (∀ d, d ∈ C ↔ d ∈ X ∧ rd_entry0_sat_l(d,i,V)) ∨
    (∀ d, d ∈ C ↔ d ∈ X ∧ ¬ rd_entry0_sat_l(d,i,V)))⟫ using J
  case total =>
    intro i _
    obtainₛ A,yes := ⟪d ∈ X | rd_entry0_sat_l(d,i,V)⟫
    obtainₛ B,no := ⟪d ∈ X | d ∉ A⟫
    have neg d := (no d).trans (and_congr_right fun dx =>
      not_congr ((yes d).trans (and_iff_right dx)))
    rcases maximal_decides_d K pow u (show M.MemberSubset A X from
      fun d da => ((yes d).mp da).1) no with au|bu
    · exact ⟨A,au,.inl yes⟩
    · exact ⟨B,bu,.inr neg⟩
  case unique =>
    rintro i _ B C ⟨bu,h|h⟩ ⟨cu,g|g⟩
    · exact Z.1.eq_of_same_members B C fun d => (h d).trans (g d).symm
    · obtain ⟨D,du,db,dc'⟩ := u.1.2.2.2 B C bu cu
      obtain ⟨d,dd⟩ := u.2.1 D du
      exact (((g d).mp (dc' d dd)).2 ((h d).mp (db d dd)).2).elim
    · obtain ⟨D,du,db,dc'⟩ := u.1.2.2.2 B C bu cu
      obtain ⟨d,dd⟩ := u.2.1 D du
      exact (((h d).mp (db d dd)).2 ((g d).mp (dc' d dd)).2).elim
    · exact Z.1.eq_of_same_members B C fun d => (h d).trans (g d).symm
  obtain ⟨B,bu,hit⟩ := gh_countable_meet Z u cc (fn0_of_function_l K hf)
  refine ⟨B,bu,?_⟩
  intro d e db eb i iw
  obtain ⟨C,_,ic⟩ := hf.2.2 i iw
  rcases ((law _ _).mp ic).2.2 with h|h
  · exact iff_of_true ((h d).mp (hit d db i C ic)).2 ((h e).mp (hit e eb i C ic)).2
  exact iff_of_false ((h d).mp (hit d db i C ic)).2 ((h e).mp (hit e eb i C ic)).2

include Z u cc in
theorem gh_answer_profile (R W H : M.Domain) (au : M.mem A U) :
    ∃ B, M.mem B U ∧ M.MemberSubset B A ∧ ∀ d e, M.mem d B → M.mem e B →
      ∀ i, M.mem i w →
        (∃ y, M.mem y R ∧ Rd_entry_d i y H ∧ Rd_entry_d d y W) →
          ∃ y, M.mem y R ∧ Rd_entry_d i y H ∧ Rd_entry_d e y W := by
  obtainₛ T,un := ⟪X ∪ w⟫
  obtainₛ V,_rel,read := ⟪d,i ∈ T | ∃ y ∈ R,
    rd_entry0_sat_l(i,y,H) ∧ rd_entry0_sat_l(d,y,W)⟫ using J
  obtain ⟨C,cu,agree⟩ := gh_word_profile Z u cc V
  obtain ⟨B,bu,ba,bc⟩ := u.1.2.2.2 A C au cu
  refine ⟨B,bu,ba,?_⟩
  intro d e db eb i iw hit
  have di := (read d i).mpr ⟨(un d).mpr (.inl (u.1.1 B bu d db)),(un i).mpr (.inr iw),hit⟩
  exact ((read e i).mp ((agree d e (bc d db) (bc e eb) i iw).mp di)).2.2

#print axioms gh_word_profile
#print axioms gh_answer_profile
end UltimateL.Intro.RankMarker
