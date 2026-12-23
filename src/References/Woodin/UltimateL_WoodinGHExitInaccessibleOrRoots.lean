import YesMetaZFC.LargeCardinals.Definitions.Basic
import UltimateL_WoodinGHSuccessorExitRoot
import UltimateL_WoodinGHMartinVoteDerivation

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_option maxHeartbeats 1100000 in
theorem gh_regular_nonlimit_hartogs {w κ : M.Domain} (omega : M.IsOmega w)
    (wk : M.mem w κ) (reg : M.IsRegularCardinal J κ) (no : ¬ M.IsWeaklyInaccessibleCardinal J w κ) :
    ∃ α, M.mem α κ ∧ M.IsInfiniteCardinal J w α ∧ M.IsHartogsNumber J κ α := by
  have card := reg.isCardinal
  have point : ∃ i, M.mem i κ ∧ ¬∃ j, M.mem j κ ∧ M.IsCardinal J j ∧ M.mem i j := by
    apply Classical.byContradiction
    intro not
    apply no
    exact ⟨⟨card,wk⟩,reg,card,fun i ik => Classical.byContradiction fun h => not ⟨i,ik,h⟩⟩
  obtain ⟨i,ik,gap⟩ := point
  have wi : M.MemberSubset w i := by
    rcases KP.ordinal_trichotomy_l K (omega.isOrdinal K) (card.1.mem ik) with eq|lt|gt
    · exact eq ▸ fun _ => id
    · exact (card.1.mem ik).transitive.memberSubset lt
    · exact (gap ⟨w,wk,ZF.omega_cardinal_l J Z omega,gt⟩).elim
  obtain ⟨α,f,ak,ac,af⟩ := ZF.small_enumeration_l J Z card ik (ZF.exists_inclusionInjection Z J (fun _ => id))
  obtain ⟨g,gi⟩ := (show M.Equinumerous J α i from ⟨f,af⟩).symm Z J
  obtain ⟨u,ui⟩ := ZF.exists_inclusionInjection Z J wi
  have inf : M.IsInfiniteCardinal J w α := ⟨ac,ZF.exists_compositionInjection Z J ui gi.1⟩
  obtain ⟨η,h⟩ := ZF.exists_hartogsNumber Z J α
  have ih := (h.2 i (card.1.mem ik)).mpr ⟨g,gi.1⟩
  rcases KP.ordinal_trichotomy_l K h.1 card.1 with eq|a|b
  · exact ⟨α,ak,inf,eq ▸ h⟩
  · exact (gap ⟨η,a,h.isCardinal Z J,ih⟩).elim
  · exact (ZF.cardinal_not_le_member_l J Z card ak ((h.2 κ card.1).mp b)).elim

set_option maxHeartbeats 1200000 in
theorem gh_exit_inaccessible_or_all_original_roots {w R θ κ : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (ko : M.IsOrdinal κ) (earlier : ∀ i, M.mem i κ → GhUnionClosed Z w R θ i)
    (fail : ¬ GhUnionClosed Z w R θ κ) : M.IsWeaklyInaccessibleCardinal J w κ ∨
    ∃ B S, GhPresented Z w R θ B ∧ M.MemberSubset B R ∧ Seed (M:=M) B R S ∧
      ∀ {Q N T E x f g}, M.IsCartesianProduct J Q w κ → Fseq_space_d J w Q N →
      Tree_d (M:=M) N T → M.MemberSubset E R →
      (∀ y, M.mem y R → (Tp_projection_d J w w Q N T y ↔ M.mem y E)) →
      M.mem x R → Kc_index_d J w f g → ∀ (φ : Formula 1 2) (cl : φ.FreeClosed),
      Rt_truth_d E R (ghTraceReal φ cl) (fun i => [x,f,g].get i) → GhNamedOriginalRoot Z R θ S x φ := by
  by_cases h : M.IsWeaklyInaccessibleCardinal J w κ
  · exact .inl h
  obtain ⟨α,ak,inf,s⟩ := gh_regular_nonlimit_hartogs Z real.1 (gh_exit_uncountable Z real ad dc th ko fail)
    (gh_exit_regular Z real ad dc th ko earlier fail) h
  exact .inr (gh_successor_exit_all_original_roots Z real ad dc th ko earlier fail ak inf s)

#print axioms gh_exit_inaccessible_or_all_original_roots
end UltimateL.Intro.RankMarker
