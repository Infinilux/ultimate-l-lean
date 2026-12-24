import UltimateL_WoodinGHWoodinCapacity
import UltimateL_WoodinGHWoodinProductFrame

/-! One actual internal section uniformly supplies the powerset
cardinal bound in every ground fibre, the product, and (by smallness)
each first-stage generic extension. -/
namespace UltimateL.Intro.RankMarker.WoodinProduct.Hod
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal FilterZF
universe u
variable {M : Structure.{u}} (Z : M.Models ZF) {I U F P w : M.Domain}
set_option maxHeartbeats 3200000

theorem capacity_section (hw : M.IsOmega w) (params : Fn0_d I P F) (u : Maximal_d (ℳ:=M) I U)
    (a B : Section I F) (wr : ∀ i : Index I, val a i=w) :
    ∃ d : Section I F, (∀ i : Index I, GhWideCapacity (hb_model_zf_l Z (param params i))
        (atRow Z params i a) (atRow Z params i B) (atRow Z params i d)) ∧
      GhWideCapacity (ZFC.models_zf_l (model_zfc Z params u)) (germ u.1 a) (germ u.1 B) (germ u.1 d) := by
  let φ : Formula 1 3 := ghWideCapacity_m (.bound 1) (.bound 2) (.bound 0)
  have fc : φ.FreeClosed := ghWideCapacity_m_freeClosed _ _ _ rfl rfl rfl
  let t : Fin 2 → Section I F := fun i => [a,B].get i
  obtain ⟨ψ,η,read⟩ := witness_schema Z φ fc params t a
  have tot (i : M.Domain) (ii : M.mem i I) : ∃ x, ψ.denote η i x := by
    let j : Index I := ⟨i,ii⟩
    let W := hb_model_zf_l Z (param params j)
    obtain ⟨d,cap⟩ := gh_wide_capacity_exists W (hb_model_zfc_l Z (param params j)) (row_omega Z hw params a wr j) (atRow Z params j B)
    exact ⟨d.val,(read j d.val).mpr ⟨d.property,(ghWideCapacity_sat_l W ((localEnv Z params j t a).push d)
      (.bound 1) (.bound 2) (.bound 0)).mpr cap⟩⟩
  obtain ⟨Y,g,fn,sel⟩ := varying_hod_schema Z params ψ η tot (fun i ii p ip x h => by
    let j : Index I := ⟨i,ii⟩
    have eq := (fn0_function_l (ZF.modelsKP Z) params).1.2 i _ _ (param_entry params j) ip
    exact eq ▸ ((read j x).mp h).elim (fun h _ => h))
  let d : Section I F := ⟨Y,g,fn,fun i p x ip ix => (sel i x ix).2 p ip⟩
  have cap (i : Index I) :=
    (ghWideCapacity_sat_l (hb_model_zf_l Z (param params i)) ((localEnv Z params i t a).push (atRow Z params i d))
      (.bound 1) (.bound 2) (.bound 0)).mp ((read i (val d i)).mp (sel _ _ (val_entry d i)).1).choose_spec
  let v : Fin 3 → Section I F := fun j => [d,a,B].get j
  let H := ZFC.models_zf_l (model_zfc Z params u)
  refine ⟨d,cap,(ghWideCapacity_sat_l H (productEnv Z u.1 v a) (.bound 1) (.bound 2) (.bound 0)).mp
    ((los Z params u φ fc v a).mpr ⟨I,u.1.2.1,fun i _ => ?_⟩)⟩
  exact (ghWideCapacity_sat_l (hb_model_zf_l Z (param params i)) (localEnv Z params i v a)
    (.bound 1) (.bound 2) (.bound 0)).mpr (cap i)

#print axioms capacity_section
end UltimateL.Intro.RankMarker.WoodinProduct.Hod
