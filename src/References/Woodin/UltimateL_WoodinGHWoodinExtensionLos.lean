import UltimateL_WoodinGHWoodinExtensionPointLos
import YesMetaZFC.Model.Forcing.Truth.ClosedTruth

/-! Formula-by-formula Łoś for the actual first name extensions by the
local point filters. Neither a product of quotient models nor choice
of a witness or a generic filter at every coordinate is assumed.
Tuples can contain *new* objects by genuine names, not just ground
parameters with checks. -/
namespace UltimateL.Intro.RankMarker.WoodinProduct.Hod
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal FilterZF BooleanZF
universe u
variable {M : Structure.{u}} (Z : M.Models ZF) {I U F P : M.Domain}
set_option maxHeartbeats 3000000

def NameTruth {N : Structure.{u}} (V : N.Models ZF) (B O z : N.Domain) (G : N.Domain → Prop)
    {n : Nat} (φ : Formula 1 n) (τ : Fin n → N.Domain) : Prop :=
  ∃ η : Env (extension_l N V B O z G) n, (∀ j, Qval_d N B O z G (τ j) (η.bound j)) ∧ Formula.satisfies η φ

private theorem local_truth {N : Structure.{u}} (V : N.Models ZF) {B O z : N.Domain} {G : N.Domain → Prop}
    (order : Cond_order_d N B O z) (gen : Generic_d N B O z G)
    {n : Nat} (φ : Formula 1 n) (fc : φ.FreeClosed) (τ : Fin n → N.Domain)
    (names : ∀ j, Name_d N B (τ j)) :
    NameTruth V B O z G φ τ ↔ ∃ p, G p ∧ Forces_d N B O z φ ⟨τ,fun _ => B⟩ p := by
  constructor
  · rintro ⟨η,values,yes⟩
    exact (forcing_closed_truth_l V order gen φ fc ⟨τ,fun _ => B⟩ η values).mpr yes
  · intro yes
    have values (j : Fin n) := name_value_l (R:=O) (z:=z) (U:=G) (names j)
    obtain ⟨a,ha⟩ := zf_name_exists_l (B:=B) V
    obtain ⟨x,_⟩ := name_value_l (R:=O) (z:=z) (U:=G) ha
    let η : Env (extension_l N V B O z G) n := ⟨fun j => (values j).choose,fun _ => x⟩
    have eq (j : Fin n) := (values j).choose_spec
    exact ⟨η,eq,(forcing_closed_truth_l V order gen φ fc ⟨τ,fun _ => B⟩ η eq).mp yes⟩

private theorem large_finite (u : Maximal_d (ℳ:=M) I U) {n : Nat} (t : Fin n → Index I → Prop)
    (each : ∀ j, Large I U (t j)) : Large I U (fun i => ∀ j, t j i) := by
  induction n with
  | zero => exact ⟨I,u.1.2.1,fun _ _ j => j.elim0⟩
  | succ n ih =>
    exact large_mono (large_and u.1 (each 0) (ih (fun j => t j.succ) (fun j => each j.succ)))
      (fun _ h => Fin.cases h.1 h.2)

private theorem name_rows (params : Fn0_d I P F) (u : Maximal_d (ℳ:=M) I U) (B s : Section I F)
    (n : Name_d (model Z u.1 F) (germ u.1 B) (germ u.1 s)) :
    Large I U (fun i => Name_d (hb_model_l Z (param params i)) (atRow Z params i B) (atRow Z params i s)) := by
  let a : Fin 2 → Section I F := fun j => [B,s].get j
  let φ : Formula 1 2 := name_m (.bound 0) (.bound 1)
  have r := (los Z params u φ (name_m_freeClosed _ _ rfl rfl) a B).mp
    ((name_sat_l _ (ZFC.models_zf_l (model_zfc Z params u)).1 (productEnv Z u.1 a B) (.bound 0) (.bound 1)).mpr n)
  exact large_mono r (fun i h =>
    (name_sat_l _ (hb_model_zf_l Z (param params i)).1 (localEnv Z params i a B) (.bound 0) (.bound 1)).mp h)

theorem extension_los (params : Fn0_d I P F) (u : Maximal_d (ℳ:=M) I U)
    (B O z : Section I F) (T : M.Domain) {n} (φ : Formula 1 n) (fc : φ.FreeClosed) (τ : Fin n → Section I F)
    (rows : Large I U (fun i =>
      Cba_d (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z (param params i)))) (atRow Z params i B) (atRow Z params i O) (atRow Z params i z) ∧
      Generic_d (hb_model_l Z (param params i)) (atRow Z params i B) (atRow Z params i O) (atRow Z params i z)
        (fun p => Rd_entry_d i.val p.val T))) :
    let H := model Z u.1 F
    let W := ZFC.models_zf_l (model_zfc Z params u)
    let U₀ := point u.1 T
    let E := extension_l H W (germ u.1 B) (germ u.1 O) (germ u.1 z) U₀
    ∀ η : Env E n, (∀ j, Qval_d H (germ u.1 B) (germ u.1 O) (germ u.1 z) U₀ (germ u.1 (τ j)) (η.bound j)) →
      (Formula.satisfies η φ ↔ Large I U (fun i =>
        NameTruth (hb_model_zf_l Z (param params i)) (atRow Z params i B) (atRow Z params i O) (atRow Z params i z)
          (fun p => Rd_entry_d i.val p.val T) φ (fun j => atRow Z params i (τ j)))) := by
  dsimp only
  intro η values
  let H := model Z u.1 F
  let W := ZFC.models_zf_l (model_zfc Z params u)
  have ba := cba Z params u B O z (large_mono rows (fun _ h => h.1))
  have co := cond_order_l H W.1 (KP.exists_pair (ZF.modelsKP W)) ba.toBoolean_d
  have gen := point_generic Z params u B O z T (large_mono rows (fun _ h => h.2))
  let v := fun j => germ u.1 (τ j)
  have eq := (forcing_closed_truth_l W co gen φ fc (⟨v,fun _ => germ u.1 B⟩) η values).symm.trans
    (pointed_name_forcing Z params u B O z T φ fc τ)
  apply eq.trans
  have names := large_finite u (fun j i =>
    Name_d (hb_model_l Z (param params i)) (atRow Z params i B) (atRow Z params i (τ j)))
    (fun j => name_rows Z params u B (τ j) (values j).choose)
  have common := large_and u.1 rows names
  have law := large_mono common (fun i h =>
    local_truth (hb_model_zf_l Z (param params i)) (cond_order_l _ (hb_model_zf_l Z (param params i)).1
      (KP.exists_pair (ZF.modelsKP (hb_model_zf_l Z (param params i)))) h.1.1.toBoolean_d)
      h.1.2 φ fc (fun j => atRow Z params i (τ j)) h.2)
  exact ⟨fun a => large_mono (large_and u.1 law a) (fun _ h => h.1.mpr h.2),
    fun a => large_mono (large_and u.1 law a) (fun _ h => h.1.mp h.2)⟩

#print axioms extension_los
end UltimateL.Intro.RankMarker.WoodinProduct.Hod
