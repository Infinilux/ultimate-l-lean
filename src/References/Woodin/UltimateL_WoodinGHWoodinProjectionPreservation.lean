import UltimateL_WoodinGHWoodinProjectionFormula
import UltimateL_WoodinGHWoodinCountableGeneric

/-! The source projection assertion is upward absolute to a full
same-ordinal inner-model embedding and in particular to any subsequent
generic extension: it uses the literal old code and the old witnesses,
not a new arbitrary set of reals. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal
open UltimateL.Sealing
variable {M N : Structure.{0}} (Z : M.Models ZF) (W : N.Models ZF)

include Z W in
theorem gh_woodin_projection_formula_up (e : FullMap M N) (ρ : Env M 6)
    (hw : M.IsOmega (ρ.bound 0))
    (truth : Formula.satisfies ρ ghWoodinProjectionFormula) :
    Formula.satisfies (image_env_l e.map ρ) ghWoodinProjectionFormula := by
  obtain ⟨y,z,yf,pair,read⟩ := (gh_woodin_projection_formula_read Z ρ).mp truth
  have code : GhWideCode Z (ρ.bound 0) (ρ.bound 1) (ρ.bound 2) := by
    obtain ⟨κ,A,ord,fs,T,R,L,B,p,t,_⟩ := read
    exact ⟨κ,A,ord,fs,T,R,L,B,p,t⟩
  have hw' := image_omega_kp_l e.map e.inj e.full Z (ZF.modelsKP W) hw
  apply (gh_woodin_projection_formula_read W (image_env_l e.map ρ)).mpr
  exact ⟨e.map y,e.map z,
    (rq_fn_image_l Z W e.map e.inj e.full _ _ _).mp yf,
    gh_code_pair_image Z W e pair,
    (gh_wide_read_absolute W Z e hw hw' code).mp read⟩

theorem gh_woodin_projection_after_forcing {P O b : M.Domain}
    (ord : Cond_order_d M P O b) {G : M.Domain → Prop}
    (gen : Generic_d M P O b G) (v : Fin 6 → M.Domain)
    (hw : M.IsOmega (v 0))
    (truth : Formula.satisfies ⟨v,fun _ => P⟩ ghWoodinProjectionFormula) :
    ∃ j : M.Domain → (extension_l M Z P O b G).Domain,
      (∀ a, Gval_d M P O b G a (j a)) ∧
        Formula.satisfies ⟨j ∘ v,fun _ => j P⟩ ghWoodinProjectionFormula := by
  let W := preserves_zf_l ord Z gen
  obtain ⟨q,qG⟩ := gen.inhabited
  obtain ⟨j,ck,full,inj⟩ := check_map_l ord Z gen qG
  let e : FullMap M (extension_l M Z P O b G) :=
    ⟨j,fun _ _ h => inj h,full⟩
  exact ⟨j,fun a => (gval_check_map_l ord Z gen qG j ck a (j a)).mpr rfl,
    gh_woodin_projection_formula_up Z W e ⟨v,fun _ => P⟩ hw truth⟩

#print axioms gh_woodin_projection_formula_up
#print axioms gh_woodin_projection_after_forcing
end UltimateL.Intro.RankMarker
