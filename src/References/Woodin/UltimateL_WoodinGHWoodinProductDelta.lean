import UltimateL_WoodinGHWoodinProductGlobal

/-! # Ambient bounded truth of native product objects

Łoś ranges over local grounds, but bounded formulas are absolute along
both full embeddings. This gives an ambient-to-ambient test without
assuming Łoś (or choice!) for an ultrapower of the ambient ZF universe. -/
namespace UltimateL.Intro.RankMarker.WoodinProduct.Hod
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal FilterZF
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {I U F P w : M.Domain}
variable (hw : M.IsOmega w) (dc : Dc_d J w) (params : Fn0_d I P F) (u : Maximal_d (ℳ:=M) I U) (cc : Cc_d w I U)
local_alias "H" => model Z u.1 F
local_alias "e" => fullMap Z hw dc params u cc

theorem native_delta {n} (φ : Formula 1 n) (hc : φ.FreeClosed) (hd : φ.IsDelta0)
    (t : Fin n → Section I F) (f : Section I F) :
    Formula.satisfies (image_env_l e.map (productEnv Z u.1 t f)) φ ↔
      Large I U fun i => Formula.satisfies (⟨fun j => val (t j) i,fun _ => val f i⟩ : Env M n) φ := by
  constructor
  · intro h
    apply large_mono ((los Z params u φ hc t f).mp ((delta0_image_l e.map e.inj e.full hd _).mpr h))
    intro i hh
    exact (ha_model_delta_l Z false (param params i) hd (localEnv Z params i t f)).mp hh
  · intro h
    apply (delta0_image_l e.map e.inj e.full hd _).mp ((los Z params u φ hc t f).mpr ?_)
    exact large_mono h fun i hh => (ha_model_delta_l Z false (param params i) hd (localEnv Z params i t f)).mpr hh

theorem native_functions (a b f : Section I F) :
    Fn0_d (e.map (germ u.1 a)) (e.map (germ u.1 b)) (e.map (germ u.1 f)) ↔
      Large I U fun i => Fn0_d (val a i) (val b i) (val f i) := by
  let t : Fin 3 → Section I F := fun j => [a,b,f].get j
  let φ : Formula 1 3 := fn0_m (.bound 0) (.bound 1) (.bound 2)
  let ρ := image_env_l e.map (productEnv Z u.1 t f)
  have h := native_delta Z hw dc params u cc φ (fn0_m_freeClosed _ _ _ rfl rfl rfl) (fn0_delta_l ..) t f
  have sat (i : Index I) := fn0_sat_l Z.1 (⟨fun j => val (t j) i,fun _ => val f i⟩ : Env M 3) (.bound 0) (.bound 1) (.bound 2)
  exact (fn0_sat_l Z.1 ρ (.bound 0) (.bound 1) (.bound 2)).symm.trans (h.trans
    ⟨fun h => large_mono h (fun i => (sat i).mp),fun h => large_mono h (fun i => (sat i).mpr)⟩)

theorem native_entry (a b f : Section I F) :
    Rd_entry_d (e.map (germ u.1 a)) (e.map (germ u.1 b)) (e.map (germ u.1 f)) ↔
      Large I U fun i => Rd_entry_d (val a i) (val b i) (val f i) := by
  let t : Fin 3 → Section I F := fun j => [a,b,f].get j
  let φ : Formula 1 3 := rd_entry0_m (.bound 0) (.bound 1) (.bound 2)
  let ρ := image_env_l e.map (productEnv Z u.1 t f)
  have h := native_delta Z hw dc params u cc φ (rd_entry0_m_freeClosed _ _ _ rfl rfl rfl) (rd_entry0_delta_l ..) t f
  have sat (i : Index I) := rd_entry0_sat_l Z.1 (⟨fun j => val (t j) i,fun _ => val f i⟩ : Env M 3) (.bound 0) (.bound 1) (.bound 2)
  exact (rd_entry0_sat_l Z.1 ρ (.bound 0) (.bound 1) (.bound 2)).symm.trans (h.trans
    ⟨fun h => large_mono h (fun i => (sat i).mp),fun h => large_mono h (fun i => (sat i).mpr)⟩)

#print axioms native_delta
#print axioms native_entry
end UltimateL.Intro.RankMarker.WoodinProduct.Hod
