import UltimateL_WoodinGHWoodinProjectionImage
import UltimateL_WoodinGHWoodinInternalCheckedForcing

/-! The checked forcing predicate in Woodin 1.63 must read the original
wide Boolean code and input real. This is the uniform closed formula
for that literal paired-real test. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive Pmax LargeCardinal
open UltimateL.Sealing UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

noncomputable def ghWoodinProjectionFormula : Formula 1 6 :=
  .existsE (.existsE (.conj
    (fn0_m (.bound 2) (.bound 2) (.bound 1))
    (.conj (ghCodePair_m (.bound 2) (.bound 5) (.bound 6) (.bound 7) (.bound 1) (.bound 0))
      (ghWideCodeRead_m (.bound 2) (.bound 3) (.bound 4) (.bound 0)))))

theorem gh_woodin_projection_formula_closed : ghWoodinProjectionFormula.FreeClosed := by
  unfold ghWoodinProjectionFormula
  exact ⟨fn0_m_freeClosed _ _ _ rfl rfl rfl,
    ghCodePair_m_freeClosed _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl,
    ghWideCodeRead_m_freeClosed _ _ _ _ rfl rfl rfl rfl⟩

theorem gh_woodin_projection_formula_read (ρ : Env M 6) :
    Formula.satisfies ρ ghWoodinProjectionFormula ↔
      ∃ y z, Fn0_d (ρ.bound 0) (ρ.bound 0) y ∧
        GhCodePair (ρ.bound 0) (ρ.bound 3) (ρ.bound 4) (ρ.bound 5) y z ∧
        GhWideCodeRead Z (ρ.bound 0) (ρ.bound 1) (ρ.bound 2) z := by
  simp only [ghWoodinProjectionFormula,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
    fn0_sat_l Z.1,ghCodePair_sat_l Z.1,ghWideCodeRead_sat_l Z (ZF.modelsKP Z) Z.1]
  rfl

/-- The actual generic realizes the fixed checked formula; the resulting
witnesses occur in the very same internal quotient extension. -/
theorem gh_woodin_checked_projection_forces {P O b w S c f g x : M.Domain}
    (ord : Cond_order_d M P O b) {G : M.Domain → Prop} (gen : Generic_d M P O b G)
    (hw : M.IsOmega w)
    (force : ∀ q, M.mem q P → q ≠ b →
      Check_forces_at_d P O b q ghWoodinProjectionFormula (fun i => [w,S,c,f,g,x].get i)) :
    GhWoodinExtensionProjection Z P O b w S c f g x G ord gen := by
  let a : Fin 6 → M.Domain := fun i => [w,S,c,f,g,x].get i
  let V := preserves_zf_l ord Z gen
  obtain ⟨j,checked,truth⟩ := gh_woodin_all_checked_forces_sound Z ord
    ghWoodinProjectionFormula gh_woodin_projection_formula_closed a gen force
  obtain ⟨q,qG⟩ := gen.inhabited
  obtain ⟨k,ck,full,inj⟩ := check_map_l ord Z gen qG
  have eq v : k v = j v := (gval_check_map_l ord Z gen qG k ck v (j v)).mp (checked v)
  have jfull v u : (extension_l M Z P O b G).mem u (j v) ↔
      ∃ a, M.mem a v ∧ j a = u := by simpa only [eq] using full v u
  have ji : Function.Injective j := by intro a b h; exact inj ((eq a).trans (h.trans (eq b).symm))
  have hw' := image_omega_kp_l j ji jfull Z (ZF.modelsKP V) hw
  refine ⟨j w,j S,j c,j f,j g,j x,checked w,checked S,checked c,checked f,checked g,checked x,hw',?_⟩
  exact (gh_woodin_projection_formula_read V (⟨j ∘ a,fun _ => j P⟩)).mp truth

#print axioms gh_woodin_projection_formula_closed
#print axioms gh_woodin_projection_formula_read
#print axioms gh_woodin_checked_projection_forces
end UltimateL.Intro.RankMarker
