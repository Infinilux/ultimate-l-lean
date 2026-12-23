import UltimateL_WoodinGHNativeJensenSuccessor
import UltimateL_WoodinGHNativeRudClosure
import UltimateL_WoodinGHOriginalDecoderFromHigherJensen

/-! A genuine presented relative Jensen successor, with no Rud
presentation hypothesis, and the original root decoder restricted
from that true higher level. The starting level still must be presented. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R θ f g A S β T x : M.Domain}

/-- Actual internal (J_{eta+1}(S)), from the actual presentation of (J_eta(S)). -/
theorem gh_native_relative_jensen_step
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (idx : Kc_index_d J w f g) (bt : M.mem β θ) (lo : Ja_d S β T)
    (old : GhNativeCarrier Z w R θ f g T) :
    ∃ γ C, M.SuccessorOf γ β ∧ M.mem γ θ ∧ Ja_d S γ C ∧
      M.mem T C ∧ M.MemberSubset T C ∧ M.MemberSubset S C ∧
      GhNativeCarrier Z w R θ f g C :=
  gh_presented_relative_jensen_successor Z real ad dc th idx bt lo old
    (fun _ up => gh_native_rud_closure Z real ad dc th idx up)

/-- Isolate the genuine original root inside the actual next Jensen layer.
The existence of the starting root presentation and the original local
ready and uniqueness tests are explicit; no output is certified ready by Rud closure. -/
theorem gh_native_relative_jensen_step_original_decoder
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (idx : Kc_index_d J w f g) (xr : M.mem x R)
    (ar : M.MemberSubset A R) (seed : Seed (M := M) A R S)
    (bt : M.mem β θ) (lo : Ja_d S β T)
    (old : GhNativeCarrier Z w R θ f g T)
    (st : M.mem S T) (ready : GhReadyAt (M := M) S T st)
    (root : GhNativeRootDecoder (M := M) T x decode) :
    GhDecoderWitness Z w R θ (fun i => [x,f,g].get i) := by
  obtain ⟨γ,C,step,_,hi,_,_,_,big⟩ := gh_native_relative_jensen_step Z real ad dc th idx bt lo old
  have trT : M.TransitiveSet T := by
    obtain ⟨_,_,_,_,wf,_,_,_⟩ := old
    exact wf.transitive
  exact gh_original_decoder_from_higher_presented_jensen Z real ad dc th idx
    xr ar seed step.predecessor_mem lo hi big trT st ready root

#print axioms gh_native_relative_jensen_step
#print axioms gh_native_relative_jensen_step_original_decoder
end UltimateL.Intro.RankMarker
