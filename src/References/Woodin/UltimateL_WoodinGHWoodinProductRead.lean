import UltimateL_WoodinGHWoodinProductFrame
import UltimateL_WoodinGHWoodinProductEnrich
import UltimateL_WoodinGHWoodinWideAbsolute

/-! # Łoś for actual ambient infinitary Borel syntax and its reading

Two distinct absoluteness steps are essential: validity and evaluation in
each full-ordinal local HOD, and validity and evaluation in the native
full-ordinal product. The code and real need not be constant across rows. -/
namespace UltimateL.Intro.RankMarker.WoodinProduct.Hod
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal FilterZF
open UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {I U F P w S : M.Domain}
variable (hw : M.IsOmega w) (dc : Dc_d J w) (params : Fn0_d I P F) (u : Maximal_d (ℳ:=M) I U) (cc : Cc_d w I U)
local_alias "H" => model Z u.1 F
local_alias "e" => fullMap Z hw dc params u cc
local_alias "W" => ZFC.models_zf_l (model_zfc Z params u)

include Z hw in
private theorem row_valid (a b c : Section I F) (ar : ∀ i : Index I, val a i=w)
    (br : ∀ i : Index I, val b i=S) (i : Index I) :
    GhWideCode (hb_model_zf_l Z (param params i)) (atRow Z params i a) (atRow Z params i b) (atRow Z params i c) ↔
      GhWideCode Z w S (val c i) := by
  let V := hb_model_zf_l Z (param params i)
  let j := rowMap Z (param params i)
  have vw := row_omega Z hw params a ar i
  have h := gh_wide_code_absolute Z V j (S:=atRow Z params i b) (c:=atRow Z params i c) vw
    (image_omega_kp_l j.map j.inj j.full V K vw) (fun o oo => ⟨⟨o,ha_ordinal_l Z false _ oo⟩,rfl⟩)
  change _ ↔ GhWideCode Z (val a i) (val b i) (val c i) at h
  rwa [ar i,br i] at h

theorem native_wide_valid (space : Fseq_space_d J w w S) (a b c : Section I F)
    (ar : ∀ i : Index I, val a i=w) (br : ∀ i : Index I, val b i=S) :
    GhWideCode Z w S (e.map (germ u.1 c)) ↔ Large I U (fun i => GhWideCode Z w S (val c i)) := by
  let t : Fin 3 → Section I F := fun j => [a,b,c].get j
  let φ : Formula 1 3 := ghWideCode_m (.bound 0) (.bound 1) (.bound 2)
  have equiv := (ghWideCode_sat_l W (ZF.modelsKP W) W.1 (productEnv Z u.1 t c) (.bound 0) (.bound 1) (.bound 2)).symm.trans
    (los Z params u φ (ghWideCode_m_freeClosed _ _ _ rfl rfl rfl) t c)
  have vw := native_omega Z hw params u a ar
  have wh := image_omega_kp_l e.map e.inj e.full W K vw
  have cut := (gh_wide_code_absolute Z W e (S:=germ u.1 b) (c:=germ u.1 c) vw wh (fun o oo =>
    (full_ordinals Z hw dc params u cc o oo).imp fun _ v => v.2)).symm.trans equiv
  rw [wh.eq_l Z.1 hw,(rigid_words Z hw dc params u cc space a b ar br).2] at cut
  have row (i : Index I) := (ghWideCode_sat_l (hb_model_zf_l Z (param params i)) (ZF.modelsKP (hb_model_zf_l Z (param params i)))
    (hb_model_zf_l Z (param params i)).1 (localEnv Z params i t c) (.bound 0) (.bound 1) (.bound 2)).trans
    (row_valid Z hw params a b c ar br i)
  exact cut.trans ⟨fun h => large_mono h (fun i => (row i).mp),fun h => large_mono h (fun i => (row i).mpr)⟩

theorem native_wide_read (space : Fseq_space_d J w w S) (a b c r : Section I F)
    (ar : ∀ i : Index I, val a i=w) (br : ∀ i : Index I, val b i=S)
    (valid : Large I U fun i => GhWideCode Z w S (val c i)) :
    GhWideCodeRead Z w S (e.map (germ u.1 c)) (e.map (germ u.1 r)) ↔
      Large I U (fun i => GhWideCodeRead Z w S (val c i) (val r i)) := by
  let t : Fin 4 → Section I F := fun j => [a,b,c,r].get j
  let φ : Formula 1 4 := ghWideCodeRead_m (.bound 0) (.bound 1) (.bound 2) (.bound 3)
  have hh := (ghWideCodeRead_sat_l W (ZF.modelsKP W) W.1 (productEnv Z u.1 t c) (.bound 0) (.bound 1) (.bound 2) (.bound 3)).symm.trans
    (los Z params u φ (ghWideCodeRead_m_freeClosed _ _ _ _ rfl rfl rfl rfl) t c)
  have vw := native_omega Z hw params u a ar
  have wh := image_omega_kp_l e.map e.inj e.full W K vw
  have ew := wh.eq_l Z.1 hw
  have es := (rigid_words Z hw dc params u cc space a b ar br).2
  have fac := gh_wide_code_absolute Z W e (S:=germ u.1 b) (c:=germ u.1 c) vw wh (fun o oo =>
    (full_ordinals Z hw dc params u cc o oo).imp fun _ v => v.2)
  rw [ew,es] at fac
  have ch := fac.mpr ((native_wide_valid Z hw dc params u cc space a b c ar br).mpr valid)
  have cut := (gh_wide_read_absolute Z W e (x:=germ u.1 r) vw wh ch).symm.trans hh
  rw [ew,es] at cut
  have row (i : Index I) (ok : GhWideCode Z w S (val c i)) :
      Formula.satisfies (localEnv Z params i t c) φ ↔ GhWideCodeRead Z w S (val c i) (val r i) := by
    let V := hb_model_zf_l Z (param params i)
    let j := rowMap Z (param params i)
    have wa := row_omega Z hw params a ar i
    have result := (ghWideCodeRead_sat_l V (ZF.modelsKP V) V.1 (localEnv Z params i t c) (.bound 0) (.bound 1) (.bound 2) (.bound 3)).trans
      (gh_wide_read_absolute Z V j (x:=atRow Z params i r) wa (image_omega_kp_l j.map j.inj j.full V K wa)
        ((row_valid Z hw params a b c ar br i).mpr ok))
    change _ ↔ GhWideCodeRead Z (val a i) (val b i) (val c i) (val r i) at result
    rwa [ar i,br i] at result
  exact cut.trans ⟨fun h => large_mono (large_and u.1 valid h) (fun i v => (row i v.1).mp v.2),
    fun h => large_mono (large_and u.1 valid h) (fun i v => (row i v.1).mpr v.2)⟩

/-- The real being tested need not be in even one of the old HODs. Adjoin
it uniformly to the parameters and keep the native image of the old code
fixed via rank-stage comparison. -/
theorem external_wide_read (space : Fseq_space_d J w w S) (a b c : Section I F)
    (ar : ∀ i : Index I, val a i=w) (br : ∀ i : Index I, val b i=S)
    (valid : Large I U fun i => GhWideCode Z w S (val c i)) {x : M.Domain} (fx : Fn0_d w w x) :
    GhWideCodeRead Z w S (e.map (germ u.1 c)) x ↔
      Large I U (fun i => GhWideCodeRead Z w S (val c i) x) := by
  obtain ⟨A,Q,qpar,en,r,rc,rv,old⟩ := real_enrichment Z hw dc params u cc fx
  have read := native_wide_read Z hw dc qpar u cc space (promote Z en a) (promote Z en b) (promote Z en c) r ar br valid
  rw [old c,rv] at read
  exact read.trans ⟨fun h => large_mono h (fun i h => (rc i) ▸ h),
    fun h => large_mono h (fun i h => (rc i).symm ▸ h)⟩

#print axioms external_wide_read
#print axioms native_wide_valid
#print axioms native_wide_read
end UltimateL.Intro.RankMarker.WoodinProduct.Hod
