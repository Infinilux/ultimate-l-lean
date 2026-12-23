import UltimateL_WoodinGHMinimum

/-! A real table for one Wadge cone at a plain level. These hypotheses
refer only to actual rows and comparison edges, not to a chosen norm. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
variable {M : Structure.{0}}

def GhReadyRealTable (w R B U C : M.Domain) : Prop :=
  (∀ A, M.MemberSubset A R → (WadgeStrict (D:=M) w R A B ∨ A=B) →
    ∃ c, M.mem c R ∧ ∀ x, M.mem x R → (Rd_entry_d c x U ↔ M.mem x A)) ∧
  (∀ c A, M.mem c R → M.MemberSubset A R →
    (∀ x, M.mem x R → (Rd_entry_d c x U ↔ M.mem x A)) → ¬ WadgeStrict (D:=M) w R B A) ∧
  ∀ c d A D, M.mem c R → M.mem d R → M.MemberSubset A R → M.MemberSubset D R →
    (∀ x, M.mem x R → (Rd_entry_d c x U ↔ M.mem x A)) →
    (∀ x, M.mem x R → (Rd_entry_d d x U ↔ M.mem x D)) →
    (Rd_entry_d c d C ↔ WadgeStrict (D:=M) w R A D)

end UltimateL.Intro.RankMarker
