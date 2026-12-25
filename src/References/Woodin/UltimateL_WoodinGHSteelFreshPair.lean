import UltimateL_WoodinGHSteelCase1NativeQuery
import UltimateL_TreeComplement

/-! The two positive sections in the fresh ground are formed by native
separation, from the actual checked trees and all its reals, rather
than by reusing the check images of the old real sets. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open UltimateL.Sealing UltimateL.Intro.WeakCollapse

universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

set_option maxHeartbeats 5300000 in
theorem gh_steel_fresh_ground_pair {P U w R A κ Y F T S : M.Domain}
    (O : Cond_order_d M P U P)
    {G} (g : Generic_d M P U P G)
    (j : FullMap M (extension_l M Z P U P G))
    (check : ∀ x, Gval_d M P U P G x (j.map x))
    (pair : GroundPair Z w R A κ Y F T S)
    (cover : Cr_force_cover_d (M:=M) P U w Y F T S) :
    let E := extension_l M Z P U P G
    let ZE := preserves_zf_l O Z g
    ∃ R' A', GroundPair ZE (j.map w) R' A' (j.map κ) (j.map Y) (j.map F) (j.map T) (j.map S) ∧
      E.MemberSubset A' R' ∧ GhSteelNativeProjection ZE (j.map w) (j.map Y) (j.map F) (j.map T) R' A' := by
  intro E ZE
  let J := kp_pair_l (ZF.modelsKP ZE)
  let jv := j.map
  obtain ⟨old,prod,fs,pos,neg,done⟩ := pair
  have ow := image_omega_kp_l jv j.inj j.full Z (ZF.modelsKP ZE) old.1
  obtain ⟨R',real⟩ := baire_exists_l J ZE ow
  let σ : Env E 6 := ⟨fun i => [jv w,jv w,jv Y,jv F,jv T,R'].get i,fun _ => R'⟩
  let code : UnarySchema 6 := ⟨closedₛ tp_projection_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) .newest ⟩
  obtain ⟨A',cut⟩ := ZF.separates_l ZE code σ R'
  have read x : E.mem x A' ↔ E.mem x R' ∧
      Tp_projection_d J (jv w) (jv w) (jv Y) (jv F) (jv T) x :=
    (cut x).trans (and_congr_right fun _ => tp_projection_sat_l J ZE.1 (σ.push x) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) .newest)
  have sep := disjoint_in_outer C ZE jv j.inj j.full old.1 prod fs pos neg done
  have total := cover.truth_l C O g jv check
  have ands x (xf : Fn0_d (jv w) (jv w) x) :
      (Tp_projection_d J (jv w) (jv w) (jv Y) (jv F) (jv T) x ↔ E.mem x A') ∧
      (Tp_projection_d J (jv w) (jv w) (jv Y) (jv F) (jv S) x ↔ ¬ E.mem x A') := by
    have rr := (real.2 x).mpr (fn0_function_l (ZF.modelsKP ZE) xf)
    have pp := (read x).trans (and_iff_right rr)
    exact ⟨pp.symm,⟨fun n ha => sep x (pp.mp ha) n,
      fun n => (total x xf).resolve_left fun h => n (pp.mpr h)⟩⟩
  exact ⟨R',A',⟨real,image_product_l jv j.inj j.full prod,image_fseq_l Z ZE jv j.inj j.full old.1 ow fs,
    image_tree_l jv j.inj j.full pos,image_tree_l jv j.inj j.full neg,ands⟩,
    fun x hx => ((read x).mp hx).1,read⟩

#print axioms gh_steel_fresh_ground_pair
end UltimateL.Intro.RankMarker
