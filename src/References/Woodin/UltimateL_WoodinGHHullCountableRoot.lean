import UltimateL_WoodinGHHullExit
import UltimateL_WoodinGHHullOmega
import UltimateL_WoodinGHCountableRootDecoder

/-! Use the regular cut at ω₁ and countable Jensen presentations directly.
This route does not assume there is a first failure of union closure. -/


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

variable {θ f g I : M.Domain} (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (idx : Kc_index_d J w f g) (xr : M.mem x R)

variable (ψ : Formula 1 3) (cl : ψ.FreeClosed) (dl : ψ.IsDelta0)
local_alias "Pat" => (⟨Definitional.ClosedFormula.of_open ψ cl⟩ : BinarySchema 1)

variable (oq : M.IsOrdinal q) (smallq : M.CardinalLessOrEqual J q w)

include real dc ar seed xr dl oq smallq in
theorem gh_hull_roots (hart : M.IsHartogsNumber J κ w)
    (graph : GhEntryGraph (M:=M) Pat q x) :
    ∃ H, Oc_club_d κ H ∧ ∀ b, M.mem b H → ∀ T, Ja_d (M:=M) S b T →
      M.TransitiveSet T ∧ (∃ st : M.mem S T, GhReadyAt (M:=M) S T st) ∧
      M.mem q T ∧ GhNativeRootDecoder (M:=M) T x (ghEntryDecoder Pat) := by
  have wk := gh_hull_omega_lt Z real.1 hart
  have reg := gh_hull_omega_regular Z real.1 dc hart
  obtain ⟨U,lev⟩ := ja_value_exists_l S P₀ κ
  have ju : Ja_d (M:=M) S κ U := ⟨hart.1,lev⟩
  have cover := gh_hull_cover Z real wk reg seed ju dc xr ψ cl dl oq smallq (fun p => (graph p).mp)
  exact gh_entry_ready_club Z real wk reg ar seed ju ψ cl dl xr ((hart.2 q oq).mpr smallq)
    cover (fun p _ t _ h => (graph p).mpr ⟨t,h⟩)

include real ad dc th idx xr dl oq smallq in
set_option maxHeartbeats 2200000 in
theorem gh_hull_decoder (graph : GhEntryGraph (M:=M) Pat q x) :
    GhDecoderWitness Z w R θ (fun i => [x,f,g].get i) := by
  obtain ⟨o,empty⟩ := KP.exists_empty K
  obtain ⟨S,seed⟩ := seed_exists Z o R
  have sub : M.MemberSubset o R := fun y h => (empty y h).elim
  have pres := gh_presented_empty Z real ad dc th empty
  obtain ⟨κ,hart⟩ := ZF.exists_hartogsNumber Z J w
  obtain ⟨H,hc,read⟩ := gh_hull_roots Z real sub seed dc xr ψ cl dl oq smallq hart graph
  obtain ⟨b,bh,_⟩ := hc.2 w (gh_hull_omega_lt Z real.1 hart)
  obtain ⟨T,jt⟩ := ja_value_exists_l S P₀ b
  have bk := hc.1.1 b bh
  have lev : Ja_d (M:=M) S b T := ⟨hart.1.mem bk,jt⟩
  obtain ⟨_,ready,_,root⟩ := read b bh T lev
  obtain ⟨E,P,F,presE,wf,rd,edge,lit⟩ :=
    gh_presented_all_countable_jensen_levels Z real ad dc th idx sub seed pres lev
      ((hart.2 b lev.1).mp bk)
  have er : M.MemberSubset E R := by
    obtain ⟨_,_,_,_,_,_,law⟩ := presE
    exact fun c ce => ((law c).mp ce).1
  exact ⟨ghEntryDecoder Pat,gh_entry_decoder_closed Pat,E,
    gh_trace_of_native_decoder_data Z real dc idx xr er _ (gh_entry_decoder_closed Pat)
      ⟨P,T,F,o,S,wf,rd,edge,lit,sub,seed,ready,root⟩,presE⟩

include dl oq smallq in
theorem gh_gap_no_hc_graph (gap : GhIndexedGap Z w R θ I x f g) :
    ¬ GhEntryGraph (M:=M) Pat q x := fun graph =>
  gap.miss (gh_hull_decoder Z gap.real gap.ad gap.dc gap.theta gap.idx gap.xr ψ cl dl oq smallq graph)

#print axioms gh_hull_roots
#print axioms gh_hull_decoder
#print axioms gh_gap_no_hc_graph
end UltimateL.Intro.RankMarker
