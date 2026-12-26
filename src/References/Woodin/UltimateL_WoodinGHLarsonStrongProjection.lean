import UltimateL_WoodinGHLarsonReverse
import UltimateL_WoodinGHLarsonSoundPullback

/-! Public entry for the application of Larson 9.4 to a strong
generic code with an ordinal move arena. The original payoff Exact is
only weakened after the no-II hypothesis is used. Neither the real
occurrence-code map nor the I strategy is an input of this entry. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_option maxHeartbeats 1200000 in
include Z in
/-- The literal code (P,L,B,τ) and original exact game's strongness
yield an actual ordinary κ-Suslin tree for that code's same E in N.
D is the ordinal legal-move arena; κ is the infinite cardinal bound
for the tree alphabet. No appeal to a different set of reals is made. -/
theorem gh_larson_9_4_of_strong_ordinal_code
    {w R θ κ D H O P L B τ Runs E Exact : M.Domain}
    (real : Baire_d J w R) (inf : M.IsInfiniteCardinal J w κ)
    (det : GhOrdinalDeterminacy Z w R θ)
    (lt : M.mem D θ) (nz : ∃ a, M.mem a D) (dκ : M.MemberSubset D κ)
    (arena : ∀ p, M.mem p D ↔ GhLarsonLegalLabel P B p)
    (hist : Fseq_space_d J w D H) (runs : M.IsFunctionSpace J Runs w D)
    (parity : Gs_parity_d (M:=M) w O)
    (bf : M.IsSetFunction J B)
    (nt : ∀ p i a, GhLarsonNamePair τ p i a → M.mem a w)
    (coverage : ∀ x, Fn0_d w w x → M.mem x E →
      ∃ G, GhLarsonFilterOn P L B κ G ∧ GhLarsonValueOn w τ G x)
    (exactRuns : M.MemberSubset Exact Runs)
    (exactSound : ∀ y, M.mem y Exact → GhLarsonSoundRun w P L B τ E y)
    (noSecond : ¬ ∃ σ, GhOrdinalWin (M:=M) false w D H O Runs Exact σ) :
    GhOrdinaryProjection Z w κ E := by
  obtain ⟨W,σ,iwin,wW⟩ := gh_larson_sound_iwin_on_ordinal Z real det lt nz hist runs
    parity bf nt exactRuns exactSound noSecond
  obtain ⟨o,empty,ow⟩ := real.1.1.1
  obtain ⟨e,step,ew⟩ := real.1.1.2 o ow
  have oe : o ≠ e := fun eq => empty o (eq.symm ▸ step.predecessor_mem)
  obtain ⟨I,ibits⟩ := KP.exists_pair K o e
  have oI := (ibits o).mpr (.inl rfl)
  have eI := (ibits e).mpr (.inr rfl)
  have Iw : M.MemberSubset I w := by
    intro b bi
    rcases (ibits b).mp bi with h|h
    · exact h.symm ▸ ow
    · exact h.symm ▸ ew
  obtain ⟨A,pb⟩ := ZF.exists_cartesianProduct Z J κ I
  obtain ⟨X,px⟩ := ZF.exists_cartesianProduct Z J w A
  obtain ⟨F,wordSpace⟩ := ZF.fseq_space_exists_l J Z real.1 X
  exact gh_larson_projection_of_generic_code_and_iwin Z real.1 inf dκ arena hist runs
    parity iwin (fun y yw => ((wW y).mp yw).2) coverage bf Iw pb px oI eI oe wordSpace

#print axioms gh_larson_9_4_of_strong_ordinal_code
end UltimateL.Intro.RankMarker
