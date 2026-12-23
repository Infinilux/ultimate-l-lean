import UltimateL_WoodinGHClubReady
import UltimateL_WoodinGHJensenBelowExit
import UltimateL_WoodinGHReadyUniformTail

/-! Local compatibility check of the two proof lines. The same ordinal q, the
same real x and the original decoder work on a club if they work at the cut. -/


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


open Pmax
variable {U q x θ f g : M.Domain}

include real wk reg ar seed in
theorem gh_club_fixed_hit (ju : Ja_d (M:=M) S κ U) (hit : GhFixedHit (M:=M) U q x) :
    ∃ H, Oc_club_d κ H ∧ ∀ b, M.mem b H →
      ∀ T, Ja_d (M:=M) S b T → M.TransitiveSet T ∧ (∃ st : M.mem S T, GhReadyAt (M:=M) S T st) ∧
        M.mem q T ∧ M.mem x T ∧ GhFixedHit (M:=M) T q x ∧ GhNativeRootDecoder (M:=M) T x decode := by
  have lim := reg.isLimitOrdinal
  have wu := ja_ordinal_subset_l P₀ seed.transitive lim.1 ju.2 w wk
  obtain ⟨a,ak,L,jl,wl,ql,xl,keep⟩ := gh_fixed_hit_support Z lim seed.transitive ju real.1 wu hit
  obtain ⟨D,dc,read⟩ := gh_club_ready Z real wk reg ar seed
  obtain ⟨P,pc,tail⟩ := oc_tail_club_l K lim ak
  obtain ⟨H,hc,test⟩ := oc_inter_club_l J Z real.1 wk reg dc pc
  refine ⟨H,hc,fun b bh T jt => ?_⟩
  obtain ⟨bd,bp⟩ := (test b).mp bh
  obtain ⟨bk,ab⟩ := (tail b).mp bp
  have lt := ja_mono_l S P₀ (jt.1.transitive a ab) jl.2 jt.2
  have tu := ja_mono_l S P₀ (lim.1.transitive b bk) jt.2 ju.2
  obtain ⟨tt,rt,ready⟩ := (read b bd).2.2 T jt.2
  have fixed := keep T lt tu tt rt
  exact ⟨tt,ready,lt q ql,lt x xl,fixed,
    (gh_fixed_hit_exists Z tt rt real.1 (lt w wl)).mpr ⟨q,fixed⟩⟩

include real wk reg ar seed in
theorem gh_club_common_of_top (ad : AD_d J) (dc : Dc_d J w)
    (ju : Ja_d (M:=M) S κ U)
    (top : ∀ x, M.mem x R → Od_d x → GhNativeRootDecoder (M:=M) U x decode) :
    ∃ b, M.mem b κ ∧ GhCommonRoot (M:=M) R S b :=
  gh_common_below_of_top Z real ad dc reg wk reg.isLimitOrdinal seed.transitive ju
    (ja_ordinal_subset_l P₀ seed.transitive ju.1 ju.2 w wk) top (gh_club_ready_cofinal Z real wk reg ar seed)

include real ar seed in
theorem gh_club_decoder_at_exit (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (idx : Kc_index_d J w f g) (ok : M.IsOrdinal κ)
    (small : ∀ i, M.mem i κ → GhUnionClosed Z w R θ i) (bad : ¬ GhUnionClosed Z w R θ κ)
    (pA : GhPresented Z w R θ A) (xr : M.mem x R) (ju : Ja_d (M:=M) S κ U)
    (hit : GhNativeRootDecoder (M:=M) U x decode) :
    GhDecoderWitness Z w R θ (fun i => [x,f,g].get i) := by
  have reg := gh_exit_regular Z real ad dc th ok small bad
  have wk := gh_exit_uncountable Z real ad dc th ok bad
  have wu := ja_ordinal_subset_l P₀ seed.transitive ok ju.2 w wk
  have tu := ja_transitive_l S P₀ seed.transitive ju.2
  have ru := plain_jensen_limit_rud Z reg.isLimitOrdinal ju
  obtain ⟨q,fixed⟩ := (gh_fixed_hit_exists Z tu ru real.1 wu).mp hit
  obtain ⟨H,hc,read⟩ := gh_club_fixed_hit Z real wk reg ar seed ju fixed
  obtain ⟨b,bh,_⟩ := hc.2 w wk
  obtain ⟨C,jc⟩ := ja_value_exists_l S P₀ b
  have bk := hc.1.1 b bh
  have lev : Ja_d (M:=M) S b C := ⟨ok.mem bk,jc⟩
  obtain ⟨_,⟨sc,ready⟩,_,_,_,root⟩ := read b bh C lev
  exact gh_original_decoder_below_first_exit Z real ad dc th idx ok small bad ar seed pA xr bk lev sc ready root

#print axioms gh_club_fixed_hit
#print axioms gh_club_common_of_top
#print axioms gh_club_decoder_at_exit
end UltimateL.Intro.RankMarker
