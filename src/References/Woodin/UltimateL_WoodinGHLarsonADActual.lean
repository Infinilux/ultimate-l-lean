import UltimateL_WoodinGHLarsonAlmostDisjointGenericRecovery
import UltimateL_WoodinGHLarsonCCCPreservesCH
import UltimateL_WoodinGHLarsonFibreAtomic
import UltimateL_WoodinGHLarsonFibreGeneric

/-! A genuine almost-disjoint coding extension in the same ambient
universe, maintaining both CH and the exact original filter. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive Pmax Pmax.Prep
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {N M : Structure.{0}} (C : N.Models ZFC) (Zₘ : M.Models ZF)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "I" => kp_pair_l (ZF.modelsKP Zₘ)

theorem gh_larson_ad_actual_extension (e : FullMap N M)
    {w κ B Q Y T P L R₀ A : N.Domain} {R : M.Domain}
    (real : Baire_d I (e.map w) R) (ad : AD_d I) (dc : Dc_d I (e.map w))
    (hw : N.IsOmega w) (wk : N.MemberSubset w κ) (first : N.IsHartogsNumber J κ w)
    (pow : N.IsPowerSetOf Q κ) (fn : Fn0_d κ Y T) (rows : Co_ad_rows_d w T)
    (O : Co_code_poset_d K w κ B Y T P L)
    (ccc : Ccc_d N J w P L P) (size : N.CardinalLessOrEqual J P κ)
    (rf : N.CardinalLessOrEqual J P R₀) (fibre : M.MemberSubset (e.map R₀) R)
    (oldPow : N.IsPowerSetOf A w) (ch : N.CardinalLessOrEqual J A κ) :
    ∃ (H : M.Domain) (g : Generic_d N P L P (fun p => M.mem (e.map p) H)),
      let G := fun p => M.mem (e.map p) H
      let E := extension_l N Z P L P G
      let ZE := preserves_zf_l O.order Z g
      ∃ (i : FullMap N E) (j : FullMap E M) (x : E.Domain),
        M.MemberSubset H (e.map P) ∧
        (∀ a, j.map (i.map a) = e.map a) ∧
        Co_code_real_d (i.map w) (i.map B) (i.map T) x ∧
        (∀ p, N.mem p P → (G p ↔ GhLarsonADRecovered
          (e.map Q) (e.map Y) (e.map T) (j.map x) (e.map p))) ∧
        (∀ a y, Gval_d N P L P G a y → j.map y = e.map a) ∧
        (∀ τ x, Qval_d N P L P G τ x → GhLarsonFibreValue e P τ H (j.map x)) ∧
        CH_d (kp_pair_l (ZF.modelsKP ZE)) := by
  obtain ⟨p,pP⟩ := O.inhabited
  have ne : p ≠ P := fun eq => KP.mem_irrefl_d K P (eq ▸ pP)
  obtain ⟨H,_,HB,g⟩ := gh_larson_fibre_generic_of_inner_real_sized_poset Zₘ Z e C real ad dc
    O.order rf fibre pP ne
  obtain ⟨j,F,jF,fixed,read⟩ := gh_larson_fibre_extension_grounded Zₘ Z e O.order HB g
  obtain ⟨a,aval,ainj,afull,x,code,codeReads⟩ := gh_larson_ad_generic_code_recovery Z O hw wk pow fn rows g
  let i : FullMap N (extension_l N Z P L P (fun p => M.mem (e.map p) H)) := ⟨a,ainj,afull⟩
  have align b : j.map (i.map b) = e.map b := fixed b (i.map b) (aval b)
  have extZF := preserves_zf_l O.order Z g
  have readAbs (p : N.Domain) (hp : N.mem p P) : M.mem (e.map p) H ↔ GhLarsonADRecovered
      (e.map Q) (e.map Y) (e.map T) (j.map x) (e.map p) := by
    let E := extension_l N Z P L P (fun p => M.mem (e.map p) H)
    let ρ : Env E 5 := ⟨fun k => [i.map Q,i.map Y,i.map T,x,i.map p].get k,fun _ => x⟩
    have h : GhLarsonADRecovered (i.map Q) (i.map Y) (i.map T) x (i.map p) ↔
        GhLarsonADRecovered (j.map (i.map Q)) (j.map (i.map Y)) (j.map (i.map T)) (j.map x) (j.map (i.map p)) :=
      (ghLarsonADRecovered_sat_l extZF.1 ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)).symm.trans
        ((delta0_image_l j.map j.inj j.full (gh_larson_ad_recovered_delta ..) ρ).trans
          (ghLarsonADRecovered_sat_l Zₘ.1 (image_env_l j.map ρ)
            (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)))
    exact (codeReads p hp).trans (by simpa only [align] using h)
  have chE := gh_larson_small_ccc_preserves_ch Z C O.order ccc hw oldPow first ch size g
  exact ⟨H,g,i,j,x,HB,align,code,readAbs,fixed,read,chE⟩

#print axioms gh_larson_ad_actual_extension
end UltimateL.Intro.RankMarker
