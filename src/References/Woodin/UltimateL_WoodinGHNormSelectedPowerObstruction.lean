import UltimateL_WoodinGHNormStageTagSupport
import UltimateL_WoodinGHNormDecoderPowerBasis
import UltimateL_WoodinGHNormChangedTag
import UltimateL_WoodinGHFlatTermCoverage

/-! Exact obstruction to transport of an actual collapsed root tape.
If an earlier genuine layer contains even a weak transitive copy of the
winning tape and its original winning row, one newly appearing subset of
the explicit power basis must obstruct transport. This does not assume
power correctness of a finite-fragment collapse. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "P₀" => ZF.models_kpi_l Z
attribute [local irreducible] ghNormExternalEval ghNormActualWindowRead
local_alias "ev" => ghNormExternalEval ghNormActualWindowRead
set_option maxHeartbeats 1600000

theorem gh_norm_selected_earlier_power_obstruction {b : Basis M} {R x f g H B P S β U t α W T r E t' F : M.Domain}
    (bs : b.Valid Z R) (dc : Dc_d J b.w) (idx : Kc_index_d J b.w f g) (xr : M.mem x R)
    (sel : GhNormCanonicalFrame Z (b:=b) R (GhNormActualRaw Z ev b.w R b.T x f g) H B P S β U t)
    (ab : M.mem α β) (stage : Ja_d S α W) (nz : ∃ i, M.mem i α)
    (tr : M.TransitiveSet T) (sub : M.MemberSubset T W)
    (tape : GhRootTape Z T b.w t' F) (ord : M.IsOrdinal t') (fn : M.IsSetFunction J F)
    (rr : M.mem r R) (er : M.MemberSubset E R) (yes : GhFixedGoal (M:=M) x f g E R)
    (least : ∀ Y, M.MemberSubset Y R → GhFixedGoal (M:=M) x f g Y R → GhSignedReducible Z R b.T E Y)
    (row : ∀ z, M.mem z R → (M.mem z E ↔ ∃ Y, Rd_entry_d r Y F ∧ M.mem z Y)) :
    ∃ C, M.mem C W ∧ (∀ W', M.MemberSubset T W' →
      (∀ u, M.mem u W' → M.MemberSubset u C → M.mem u T) → GhRootTape Z W' b.w t' F) ∧
      ∃ u, M.mem u W ∧ M.MemberSubset u C ∧ ¬ M.mem u T := by
  have trW := ja_transitive_l S P₀ sel.genuine.seed.transitive stage.2
  have rud := gh_flat_closed_stage Z stage nz
  obtain ⟨C,cu,carry⟩ := gh_norm_decoder_one_power Z tr sub rud tape
  refine ⟨C,cu,carry,?_⟩
  apply Classical.byContradiction
  intro no
  have all u (uw : M.mem u W) (uc : M.MemberSubset u C) : M.mem u T :=
    Classical.byContradiction (fun h=>no ⟨u,uw,uc,h⟩)
  have root := carry W sub all
  have wW : M.mem b.w W := by
    obtain ⟨_,_,_,_,_,_,_,_,wt,_⟩ := root
    exact wt
  have hit := (gh_root_tape_read Z trW rud bs.reals.1 wW).mpr root
  have rs : M.mem R S := by
    obtain ⟨p,pr,tc⟩ := sel.genuine.seed
    exact tc.1 p tc.2.1 R ((pr R).mpr (.inr rfl))
  have ru := ja_seed_l S P₀ stage.2 R rs
  have read z (zr : M.mem z R) : M.mem z E ↔ St_d W ghNormODRealRead_m (fun i=>[z,r,t'].get i) :=
    (row z zr).trans ((gh_norm_stage_same_tag Z trW rud bs.reals.1 wW hit fn r z
      (trW R ru r rr) (trW R ru z zr)).symm)
  exact gh_norm_selected_no_earlier_changed_tag Z bs dc idx xr sel ab stage ord rr er yes least read

#print axioms gh_norm_selected_earlier_power_obstruction
end UltimateL.Intro.RankMarker
