import UltimateL_WoodinGHWoodinWeakCut
import YesMetaZFC.SetTheory.InnerModel.RankAbsolute

/-! The actual outer-rank cut in Woodin's weak closure definition.
Ranks are compared by rank certificates, with no external
well-foundedness assumption on either model. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive Pmax
open UltimateL.Sealing WoodinProduct.Hod
variable {M N : Structure.{0}} (Z : M.Models ZF) (V : N.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "I" => kp_pair_l (ZF.modelsKP V)
set_option maxHeartbeats 3200000

include V in
theorem gh_woodin_weak_rank_cut (e : FullMap N M) (onto : ∀ a, M.IsOrdinal a → ∃ b, e.map b=a)
    {w R S : M.Domain}
    (cuts : ∀ A : N.Domain, ∃ P : N.Domain, ∀ t, M.mem t (e.map P) ↔ M.mem t (e.map A) ∧ GhWideEquivPair Z w R S t)
    {r L : M.Domain} (rank : V_d J r L) :
    ∃ P : N.Domain, ∀ t : M.Domain, M.mem t (e.map P) ↔
      M.mem t L ∧ (∃ u : N.Domain, e.map u=t) ∧ GhWideEquivPair Z w R S t := by
  have ro := v_ordinal_l J rank
  obtain ⟨a,rfl⟩ := onto r ro
  have ao := (KP.kp_ord_image_l (ZF.modelsKP V) K e.map e.inj e.full (a:=a)).mpr ro
  obtain ⟨A,ra⟩ := ZF.v_exists_l I V ao
  obtain ⟨P,read⟩ := cuts A
  have abs := rk_image_mem_l V Z e.map e.inj e.full ra rank
  refine ⟨P,fun t => (read t).trans ⟨?_,?_⟩⟩
  · rintro ⟨ha,same⟩
    obtain ⟨i,iA,rfl⟩ := (e.full A t).mp ha
    exact ⟨(abs i).mp iA,⟨i,rfl⟩,same⟩
  · rintro ⟨tL,⟨i,rfl⟩,same⟩
    exact ⟨e.mem.mpr ((abs i).mpr tL),same⟩

#print axioms gh_woodin_weak_rank_cut
end UltimateL.Intro.RankMarker
