import UltimateL_WoodinGHOmegaOneCover
import UltimateL_WoodinGHDecoderTask
import UltimateL_SteelForcingLift

/-! A finite bound on the known decoder obstruction. Any solution with either
sign Suslin on an alphabet of cardinality at most ℵ₁ already works; there
are no homogeneity, OD, weak-basis, or uniform-alphabet hypotheses. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Sealing.Reduction UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R θ κ μ P E B : M.Domain}
variable (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)

theorem gh_projection_alphabet_injection (hw : M.IsOmega w)
    (small : M.CardinalLessOrEqual J P κ) (prj : GhOrdinaryProjection Z w P E) :
    GhOrdinaryProjection Z w κ E := by
  obtain ⟨e,inj⟩ := small
  obtain ⟨Q,H,T,pr,fs,tr,read⟩ := prj
  obtainₛ D,pair := ⟪w × κ⟫ using J
  obtain ⟨G,gs⟩ := ZF.fseq_space_exists_l J Z hw D
  obtain ⟨_,map⟩ := exists_coord_inj Z pr pair inj
  obtain ⟨U,tr',_,same⟩ := recode_tree_of_inj Z hw map fs gs tr
  exact ⟨D,G,U,pair,gs,tr',fun x xf => (same x).trans (read x xf)⟩

include real ad dc th in
set_option maxHeartbeats 1500000 in
theorem gh_present_one_sign_below_omega_two (one : M.IsHartogsNumber J κ w)
    (two : M.IsHartogsNumber J μ κ) (pt : M.mem P μ) (er : M.MemberSubset E R)
    (sign : GhOrdinaryProjection Z w P E ∨
      ∃ B, (∀ x, M.mem x B ↔ M.mem x R ∧ ¬ M.mem x E) ∧ GhOrdinaryProjection Z w P B) :
    GhPresented Z w R θ E := by
  have card := (two.2 P (two.1.mem pt)).mp pt
  have get {Y} (yr : M.MemberSubset Y R) (p : GhOrdinaryProjection Z w P Y) :
      GhPresented Z w R θ Y := by
    obtain ⟨_,_,_,pair,fs,tr,test⟩ := gh_projection_alphabet_injection Z real.1 card p
    exact (gh_omega_one_tree Z real ad dc th one pair fs tr yr test).1
  rcases sign with p | ⟨B,neg,p⟩
  · exact get er p
  · have b := get (fun x xb => ((neg x).mp xb).1) p
    apply (gh_plain_complement (A := E) (E := B) Z real ad dc th b ?_).1
    intro x
    constructor
    · exact fun xe => ⟨er x xe,fun xb => ((neg x).mp xb).2 xe⟩
    · exact fun ⟨xr,no⟩ => Classical.byContradiction fun n => no ((neg x).mpr ⟨xr,n⟩)

include real ad dc th in
theorem gh_decoder_omission_above_omega_one (one : M.IsHartogsNumber J κ w)
    (two : M.IsHartogsNumber J μ κ) (v : Fin 3 → M.Domain)
    (no : ¬ GhDecoderWitness Z w R θ v) (φ : Formula 1 2) (cl : φ.FreeClosed)
    (er : M.MemberSubset E R) (sol : Rt_truth_d E R (ghTraceReal φ cl) v)
    (comp : ∀ x, M.mem x B ↔ M.mem x R ∧ ¬ M.mem x E) (oP : M.IsOrdinal P)
    (tree : GhOrdinaryProjection Z w P E ∨ GhOrdinaryProjection Z w P B) :
    M.MemberSubset μ P := by
  rcases KP.ordinal_trichotomy_l K two.1 oP with eq | lp | pl
  · exact eq ▸ fun _ => id
  · exact oP.transitive.memberSubset lp
  · exact (no ⟨φ,cl,E,gh_present_one_sign_below_omega_two Z real ad dc th one two pl er
      (tree.imp id (fun p => ⟨B,comp,p⟩)) |> fun h => ⟨sol,h⟩⟩).elim

#print axioms gh_projection_alphabet_injection
#print axioms gh_present_one_sign_below_omega_two
#print axioms gh_decoder_omission_above_omega_one
end UltimateL.Intro.RankMarker
