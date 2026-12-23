import UltimateL_WoodinGHHullScheme
import UltimateL_WoodinGHWitnessDigitExit
import UltimateL_WoodinGHNamedFormula

/-! At first exit, an ambient existential bounded definition of the entries
with a countable ordinal parameter suffices. No low witness is assumed. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative

variable {S κ B C T F X Y a b w : M.Domain}
local_alias "P₀" => ZF.models_kpi_l Z

variable {A R : M.Domain} (real : Baire_d J w R) (wk : M.mem w κ)
    (reg : M.IsRegularCardinal J κ) (ar : M.MemberSubset A R) (seed : Seed (M := M) A R S)


variable {U : M.Domain} (ju : Ja_d (M:=M) S κ U)

open Pmax
variable {G H i j t v n r s x e p q z α E : M.Domain}

variable {D m k c u y l : M.Domain}

variable {θ f g : M.Domain} (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (idx : Kc_index_d J w f g) (ok : M.IsOrdinal κ)
    (small : ∀ i, M.mem i κ → GhUnionClosed Z w R θ i) (bad : ¬ GhUnionClosed Z w R θ κ)
    (pA : GhPresented Z w R θ A) (xr : M.mem x R)

variable (ψ : Formula 1 3) (cl : ψ.FreeClosed) (dl : ψ.IsDelta0)
local_alias "Pat" => (⟨Definitional.ClosedFormula.of_open ψ cl⟩ : BinarySchema 1)

variable (oq : M.IsOrdinal q) (smallq : M.CardinalLessOrEqual J q w)
    (introP : ∀ p, M.mem p x → ∃ t, Pat.denote (ja_env_l q) p t)

include real wk reg seed ju dc dl xr oq smallq introP in
theorem gh_hull_cover : GhEntryCover (M:=M) Pat q x U := by
  have qh := gh_counted_subset Z real.1 oq.transitive smallq (show M.MemberSubset q q from fun _ => id)
  have xh := (gh_counted_omega_reals Z real.1).2 x (fn0_of_function_l K ((real.2 x).mp xr))
  intro p px
  exact (gh_hull_cut_iff Z ψ cl dl real dc wk reg seed ju (gh_hc_trans x xh p px) qh).mp (introP p px)

include real ar seed ju ad dc th idx ok small bad pA xr dl oq smallq introP in
theorem gh_hull_entry_exit
    (sound : ∀ p, M.mem p U → ∀ t, M.mem t U → Pat.denote (ja_env_l q) p t → M.mem p x) :
    GhDecoderWitness Z w R θ (fun i => [x,f,g].get i) := by
  have wk := gh_exit_uncountable Z real ad dc th ok bad
  have reg := gh_exit_regular Z real ad dc th ok small bad
  have qh := gh_counted_subset Z real.1 oq.transitive smallq (show M.MemberSubset q q from fun _ => id)
  have qu := gh_hc_cut Z real wk reg seed ju qh
  have qk := ((gh_cut_ready Z real wk reg ar seed ju).2.2.2.2 q).mpr ⟨qu,oq⟩
  have cover := gh_hull_cover Z real wk reg seed ju dc xr ψ cl dl oq smallq introP
  exact gh_entry_decoder_at_exit Z real ar seed ju ψ cl dl xr qk cover sound ad dc th idx ok small bad pA

include real ar seed ju ad dc th idx ok small bad pA xr dl oq smallq in
theorem gh_hull_graph_exit (graph : GhEntryGraph (M:=M) Pat q x) :
    GhDecoderWitness Z w R θ (fun i => [x,f,g].get i) :=
  gh_hull_entry_exit Z real ar seed ju ad dc th idx ok small bad pA xr ψ cl dl oq smallq
    (fun p => (graph p).mp) (fun p _ t _ h => (graph p).mpr ⟨t,h⟩)

#print axioms gh_hull_cover
#print axioms gh_hull_entry_exit
#print axioms gh_hull_graph_exit
end UltimateL.Intro.RankMarker
