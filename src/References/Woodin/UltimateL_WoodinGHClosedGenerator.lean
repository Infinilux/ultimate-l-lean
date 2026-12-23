import UltimateL_WoodinGHConeSeedClosure
import UltimateL_WoodinGHGeneratorRoot

/-! In the closed branch the sole input for a homogeneous replacement
decoder with the very same formula is a presented generator of some
actual ready level at which the formula singles out the real. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_option maxHeartbeats 1300000 in
theorem gh_presented_decoder_iff_presented_generator {w R θ x f g : M.Domain}
    (real : Baire_d J w R) (dc : Dc_d J w) (th : Theta J R θ)
    (all : GhPresentedSeedClosed Z w R θ) (xr : M.mem x R) (idx : Kc_index_d J w f g)
    (φ : Formula 1 2) (cl : φ.FreeClosed) :
    (∃ E, M.MemberSubset E R ∧ GhPresented Z w R θ E ∧
      Rt_truth_d E R (ghTraceReal φ cl) (fun i => [x,f,g].get i)) ↔
    ∃ A U T, M.MemberSubset A R ∧ GhPresented Z w R θ A ∧ Seed (M:=M) A R U ∧ M.TransitiveSet T ∧
      (∃ st : M.mem U T, GhReadyAt (M:=M) U T st) ∧ GhNativeRootDecoder (M:=M) T x φ := by
  constructor
  · rintro ⟨E,er,ep,pass⟩
    obtain ⟨S,t⟩ := seed_exists Z E R
    have root := gh_actual_named_original_root Z real dc th er t xr idx er (t.contains_left Z) φ cl pass
    obtain ⟨A,U,T,named,ar,seed,tr,ready,d⟩ :=
      (gh_named_root_iff_named_generator Z real th t xr φ cl).mp root
    exact ⟨A,U,T,ar,all E S ep t A ar named,seed,tr,ready,d⟩
  · rintro ⟨A,U,T,ar,ap,seed,tr,ready,d⟩
    have root := (gh_named_root_iff_named_generator Z real th seed xr φ cl).mpr
      ⟨A,U,T,seed.contains_left Z,ar,seed,tr,ready,d⟩
    obtain ⟨E,er,_,ep,pass⟩ := gh_decoder_of_named_root_in_closed_seed Z real dc th all ap seed xr idx φ cl root
    exact ⟨E,er,ep,pass⟩

#print axioms gh_presented_decoder_iff_presented_generator
end UltimateL.Intro.RankMarker
