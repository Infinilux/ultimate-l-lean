import UltimateL_WoodinGHHcTruthClub

/-! An arbitrary definition over HC with a countable ordinal
parameter suffices for the decoder task. No closure at ω₁ is assumed. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative
open Pmax
local_alias "P₀" => ZF.models_kpi_l Z
variable {S κ T F b w E H R P o q f g h i x y c θ : M.Domain}
variable (dc : Dc_d J w) (real : Baire_d J w R)
variable (φ : Kh_form_m 2)
local_alias "Test" => ghHcCompiled φ

variable (xr : M.mem x R) (oq : M.IsOrdinal q) (sq : M.CardinalLessOrEqual J q w)

variable (ad : AD_d J) (th : Theta J R θ) (idx : Kc_index_d J w f g)

include real ad dc th idx xr oq sq in
set_option maxHeartbeats 1700000 in
theorem gh_hc_truth_decoder (defn : GhHcDefines (M:=M) φ w R q x) :
    GhDecoderWitness Z w R θ (fun i => [x,f,g].get i) := by
  obtain ⟨o,empty⟩ := KP.exists_empty K
  obtain ⟨S,seed⟩ := seed_exists Z o R
  have sub : M.MemberSubset o R := fun y h => (empty y h).elim
  have pres := gh_presented_empty Z real ad dc th empty
  obtain ⟨κ,hart⟩ := ZF.exists_hartogsNumber Z J w
  obtain ⟨H,hc,read⟩ := gh_hc_truth_club Z dc real φ xr oq sq sub seed hart defn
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
  exact ⟨ghHcDecode Test,gh_hc_decode_closed Test,E,
    gh_trace_of_native_decoder_data Z real dc idx xr er _ (gh_hc_decode_closed Test)
      ⟨P,T,F,o,S,wf,rd,edge,lit,sub,seed,ready,root⟩,presE⟩

include oq sq in
theorem gh_gap_no_hc_truth {I : M.Domain} (gap : GhIndexedGap Z w R θ I x f g) :
    ¬ GhHcDefines (M:=M) φ w R q x := fun defn =>
  gap.miss (gh_hc_truth_decoder Z gap.dc gap.real φ gap.xr oq sq gap.ad gap.theta gap.idx defn)

#print axioms gh_hc_truth_decoder
#print axioms gh_gap_no_hc_truth
end UltimateL.Intro.RankMarker
