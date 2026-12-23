import UltimateL_WoodinGHNativeJensenZero
import UltimateL_WoodinGHNativeJensenReadyAboveOmega
import UltimateL_WoodinGHGenuineJensenOmega

/-! A fully genuine starting construction, continuing to the first
internal limit in one chart; it explicitly does not close the ready test.
The output graph is presented without any Martin vote or union hypothesis. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

theorem gh_presented_true_jensen_omega_from_seed {w R θ f g A S : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (idx : Kc_index_d J w f g) (ar : M.MemberSubset A R)
    (seed : Seed (M := M) A R S) (pA : GhPresented Z w R θ A) :
    ∃ T, Ja_d S w T ∧ GhNativeCarrier Z w R θ f g T ∧
      ∃ st : M.mem S T, ¬ GhReadyAt (M := M) S T st := by
  obtain ⟨o,em,_,lo,base⟩ := gh_presented_relative_jensen_zero Z real ad dc th idx ar seed pA
  obtain ⟨T,lev,native⟩ := gh_presented_jensen_omega Z real ad dc th idx base
  have ow : M.mem o w := by
    obtain ⟨e,emp,ew⟩ := real.1.1.1
    have eq : e = o := Z.1.eq_of_same_members e o (fun x =>
      ⟨fun xe => (emp x xe).elim,fun xo => (em x xo).elim⟩)
    exact eq ▸ ew
  let z := ZF.models_kpi_l Z
  have st := ja_mem_l S z ow lo.2 lev.2
  exact ⟨T,lev,native,st,gh_native_jensen_omega_not_ready Z real seed lev
    (ja_transitive_l S z seed.transitive lev.2) st⟩

#print axioms gh_presented_true_jensen_omega_from_seed
end UltimateL.Intro.RankMarker
