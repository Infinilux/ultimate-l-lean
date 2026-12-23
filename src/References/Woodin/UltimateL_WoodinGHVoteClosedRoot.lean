import UltimateL_WoodinGHDecoderTask
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded
open Pmax InnerModel.Relative
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

/-- Only the answers to the current query have to be topologically closed.
No requirement is imposed on either the word or the full slice. -/
def GhClosedAnswers (I R Y : M.Domain) {k : Nat} (p : Rt_form_m (k+1))
    (v : Fin k → M.Domain) : Prop :=
  ∀ x, M.mem x R →
    (∀ s, M.mem s I → M.MemberSubset s x →
      ∃ y, M.mem y R ∧ M.MemberSubset s y ∧ Rt_truth_d Y R p (Fin.cases y v)) →
    Rt_truth_d Y R p (Fin.cases x v)

/-- In fact closed fibres stabilize exactly as sets on a large family.
One only stabilizes their countable cylinder-hit profile; no section or
selector of reals from the fibres is constructed. -/
theorem gh_closed_answer_stability {w R I G h X U A : M.Domain}
    (hw : M.IsOmega w) (idx : Fseq_space_d J w w I)
    (u : Maximal_d (ℳ := M) X U) (cc : FilterZF.Cc_d w X U)
    (au : M.mem A U) {k} (p : Rt_form_m (k+1)) (v : Fin k → M.Domain)
    (closed : ∀ d Y, M.mem d A → GhWordSlice (M := M) R G h d Y →
      GhClosedAnswers (M := M) I R Y p v) :
    ∃ B, M.mem B U ∧ M.MemberSubset B A ∧
      ∀ d e Y T, M.mem d B → M.mem e B →
        GhWordSlice (M := M) R G h d Y → GhWordSlice (M := M) R G h e T →
        ∀ x, M.mem x R →
          (Rt_truth_d Y R p (Fin.cases x v) ↔ Rt_truth_d T R p (Fin.cases x v)) := by
  obtain ⟨H,tests⟩ := gh_cylinder_tests Z hw idx R
  obtain ⟨W,read⟩ := gh_slice_relation Z A R G h p v
  obtain ⟨B,bu,ba,profile⟩ := gh_answer_profile Z u cc R W H au
  refine ⟨B,bu,ba,?_⟩
  have transfer d e Y T (db : M.mem d B) (eb : M.mem e B)
      (sd : GhWordSlice (M := M) R G h d Y) (se : GhWordSlice (M := M) R G h e T)
      x (xr : M.mem x R) (yes : Rt_truth_d Y R p (Fin.cases x v)) :
      Rt_truth_d T R p (Fin.cases x v) := by
    apply closed e T (ba e eb) se x xr
    intro s si sx
    obtain ⟨i,iw,law⟩ := tests s si
    have word : Rd_entry_d d x W := (read d x).mpr ⟨ba d db,xr,fun Y' sl' =>
      gh_word_slice_unique Z sd sl' ▸ yes⟩
    obtain ⟨y,yr,iy,ey⟩ := profile d e db eb i iw ⟨x,xr,(law x xr).mpr sx,word⟩
    exact ⟨y,yr,(law y yr).mp iy,((read e y).mp ey).2.2 T se⟩
  intro d e Y T db eb sd se x xr
  exact ⟨transfer d e Y T db eb sd se x xr,transfer e d T Y eb db se sd x xr⟩

theorem gh_fixed_answer_of_closed_fibres {w R I G h X U : M.Domain}
    (hw : M.IsOmega w) (idx : Fseq_space_d J w w I)
    (u : Maximal_d (ℳ := M) X U) (cc : FilterZF.Cc_d w X U)
    {k} (p : Rt_form_m (k+1)) (v : Fin k → M.Domain)
    (closed : GhSliceLarge (M := M) U R G h
      (fun Y => GhClosedAnswers (M := M) I R Y p v)) :
    GhFixedAnswer (M := M) U R G h p v := by
  intro nonempty
  obtain ⟨A,au,info⟩ := (gh_slice_and u).mpr ⟨closed,nonempty⟩
  obtain ⟨B,bu,ba,stable⟩ := gh_closed_answer_stability Z hw idx u cc au p v
    (fun d Y da sy => (info d Y da sy).1)
  obtain ⟨d,db⟩ := u.2.1 B bu
  obtain ⟨Y,sy⟩ := gh_word_slice Z R G h d
  obtain ⟨x,xr,xp⟩ := (info d Y (ba d db) sy).2
  exact ⟨x,xr,B,bu,fun e T eb st => (stable d e Y T db eb sy st x xr).mp xp⟩

#print axioms gh_closed_answer_stability
#print axioms gh_fixed_answer_of_closed_fibres
end UltimateL.Intro.RankMarker
