import UltimateL_WoodinGHAllCountableJensen
import UltimateL_WoodinGHNativeJensenZero
import UltimateL_WoodinGHNativeJensenStep
import UltimateL_WoodinGHLeastOriginalRootLayer
/-! Every *internally countable* genuine level of a presented generator is
presented. For such an original passing root the *original* decoder is proved,
not a replacement test. If it cannot be obtained this way, the least passing
level of the original generator is necessarily internally uncountable. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R θ f g A S β T x : M.Domain}
variable (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (th : Theta J R θ) (idx : Kc_index_d J w f g)
    (ar : M.MemberSubset A R) (seed : Seed (M := M) A R S) (pA : GhPresented Z w R θ A)

include real ad dc th idx ar seed pA in
set_option maxHeartbeats 1600000 in
theorem gh_presented_all_countable_jensen_levels
    (lev : Ja_d (M := M) S β T) (count : M.CardinalLessOrEqual J β w) :
    GhNativeCarrier Z w R θ f g T := by
  obtain ⟨o,oe,_,ol,base⟩ := gh_presented_relative_jensen_zero Z real ad dc th idx ar seed pA
  rcases KP.ordinal_trichotomy_l K ol.1 lev.1 with eq|lt|gt
  · subst β
    exact Eq.mp (congrArg (GhNativeCarrier Z w R θ f g) (Relative.ja_value_unique_l S (ZF.models_kpi_l Z) ol.2 lev.2)) base
  · obtain ⟨E,P,F,pres,wc,rd,ed,lit⟩ := base
    have start : GhNativeAt Z w R θ f g S F := by
      refine ⟨E,P,pres,wc,?_,ed,fun z zr q eq => lit z q zr eq⟩
      intro a b
      exact (rd a b).trans (and_congr_right fun _ => and_congr_right fun _ => exists_congr fun _ => and_comm)
    obtain ⟨H,⟨U,ul,chart⟩,_⟩ := gh_all_internally_countable_jensen Z real ad dc th idx lev.1 count o lt F ⟨S,ol.2,start⟩
    obtain ⟨B,Q,bp,wf,read,edge,marks⟩ := gh_nativeAt_parts Z chart
    have Ueq := Relative.ja_value_unique_l S (ZF.models_kpi_l Z) ul lev.2
    exact Eq.mp (congrArg (GhNativeCarrier Z w R θ f g) Ueq) ⟨B,Q,H,bp,wf,read,edge,marks⟩
  · exact (oe _ gt).elim

include real ad dc th idx ar seed pA in
theorem gh_countable_original_root_decoder
    (xr : M.mem x R) (bt : M.mem β θ) (lev : Ja_d (M := M) S β T)
    (count : M.CardinalLessOrEqual J β w) (st : M.mem S T)
    (ready : GhReadyAt (M := M) S T st) (root : GhNativeRootDecoder (M := M) T x decode) :
    GhDecoderWitness Z w R θ (fun i => [x,f,g].get i) :=
  gh_native_relative_jensen_step_original_decoder Z real ad dc th idx xr ar seed bt lev
    (gh_presented_all_countable_jensen_levels Z real ad dc th idx ar seed pA lev count) st ready root

include real ad dc th idx ar seed pA in
theorem gh_original_decoder_or_uncountable_least_root
    (all : ∀ y, La_d S y) (xr : M.mem x R) (od : Od_d x) :
    GhDecoderWitness Z w R θ (fun i => [x,f,g].get i) ∨
      ∃ β T, ¬ M.CardinalLessOrEqual J β w ∧ M.mem β θ ∧ Ja_d (M := M) S β T ∧
        M.TransitiveSet T ∧ (∃ st : M.mem S T, GhReadyAt (M := M) S T st) ∧
        GhNativeRootDecoder (M := M) T x decode ∧
        (∀ γ Q, M.mem γ β → Ja_d (M := M) S γ Q → M.TransitiveSet Q →
          (∃ sq : M.mem S Q, GhReadyAt (M := M) S Q sq) → ¬ GhNativeRootDecoder (M := M) Q x decode) := by
  obtain ⟨b,Q,bt,lev,tr,⟨st,ready⟩,root,_,min⟩ := gh_least_original_root_layer Z real idx th ar seed all xr od
  by_cases count : M.CardinalLessOrEqual J b w
  · exact .inl (gh_countable_original_root_decoder Z real ad dc th idx ar seed pA xr bt lev count st ready root)
  · exact .inr ⟨b,Q,count,bt,lev,tr,⟨st,ready⟩,root,min⟩

#print axioms gh_presented_all_countable_jensen_levels
#print axioms gh_countable_original_root_decoder
#print axioms gh_original_decoder_or_uncountable_least_root
end UltimateL.Intro.RankMarker
