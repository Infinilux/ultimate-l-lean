import UltimateL_WoodinGHWoodinInternalCheckedForcing
import YesMetaZFC.Model.Forcing.Homogeneous.HOD
import YesMetaZFC.Model.Forcing.Collapse.ProductTopTruth

/-! A weakly homogeneous forcing which forces a fixed checked formula
somewhere forces it below every positive condition. This precise
universal statement is the one transferred by Łoś in Woodin 1.63. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

include Z in
theorem gh_woodin_homogeneous_all_checked {P O b : M.Domain}
    (ord : Cond_order_d M P O b) (hom : Whom_d M P O b)
    {n : Nat} (φ : Formula 1 n) (fc : φ.FreeClosed) (v : Fin n → M.Domain)
    (positive : Gforce_d M P O b φ v) :
    ∀ q, M.mem q P → q ≠ b → Check_forces_at_d P O b q φ v := by
  intro q qP qnz
  obtain ⟨ρ,checks,names⟩ := check_env_l Z qP v
  have f : Forces_d M P O b φ ρ q := by
    apply (forces_regular_l ord Z φ ρ names).2 q qP qnz
    intro r rq
    apply Classical.byContradiction
    intro no
    have neg : Forces_d M P O b (.neg φ) ρ r :=
      (forces_neg_l Z.1 φ ρ r).mpr (fun s sr h => no ⟨s,sr,h⟩)
    have ng := gforce_change_base_l ord Z (.neg φ) fc v ρ qP checks rq neg
    exact whom_consistent_l ord Z hom φ fc v positive ng
  refine ⟨qP,qnz,q,q,qP,qP,ord.refl q qP,ord.refl q qP,ρ.bound,checks,?_⟩
  exact (forces_env_l Z.1 φ fc ρ ⟨ρ.bound,fun _ => P⟩ (fun _ => rfl) q).mp f

/-- Truth of the same literal checked formula in one actual generic
extension gives the universal forcing statement in its ground. -/
theorem gh_woodin_homogeneous_generic_all_checked {P O b : M.Domain}
    (ord : Cond_order_d M P O b) (hom : Whom_d M P O b)
    {n : Nat} (φ : Formula 1 n) (fc : φ.FreeClosed) (v : Fin n → M.Domain)
    {G : M.Domain → Prop} (gen : Generic_d M P O b G)
    (j : M.Domain → (extension_l M Z P O b G).Domain)
    (old : ∀ a, Gval_d M P O b G a (j a))
    (truth : Formula.satisfies ⟨j ∘ v,fun _ => j P⟩ φ) :
    ∀ q, M.mem q P → q ≠ b → Check_forces_at_d P O b q φ v := by
  obtain ⟨q,qG⟩ := gen.inhabited
  obtain ⟨k,ck,_,_⟩ := check_map_l ord Z gen qG
  have eq a : k a = j a := (gval_check_map_l ord Z gen qG k ck a (j a)).mp (old a)
  have pos := gforce_of_truth_l ord Z gen qG k ck φ fc v ⟨j ∘ v,fun _ => j P⟩
    (fun i => eq (v i)) truth
  exact gh_woodin_homogeneous_all_checked Z ord hom φ fc v pos

/-- The actual finite-sequence collapse is weakly homogeneous by the
native coordinate-swap construction. Thus a checked formula true in one
collapse generic is forced by every positive condition of that exact
collapse. -/
theorem gh_woodin_collapse_generic_all_checked
    {P O w κ : M.Domain} (hw : M.IsOmega w)
    (space : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) w κ P)
    (order : ∀ p q, Entry_d M p q O ↔ M.mem p P ∧ M.mem q P ∧ M.MemberSubset q p)
    (ord : Cond_order_d M P O P)
    {n : Nat} (φ : Formula 1 n) (fc : φ.FreeClosed) (v : Fin n → M.Domain)
    {G : M.Domain → Prop} (gen : Generic_d M P O P G)
    (j : M.Domain → (extension_l M Z P O P G).Domain)
    (old : ∀ a, Gval_d M P O P G a (j a))
    (truth : Formula.satisfies ⟨j ∘ v,fun _ => j P⟩ φ) :
    ∀ q, M.mem q P → q ≠ P → Check_forces_at_d P O P q φ v :=
  gh_woodin_homogeneous_generic_all_checked Z ord
    (fseq_whom_l Z hw space order) φ fc v gen j old truth

#print axioms gh_woodin_homogeneous_all_checked
#print axioms gh_woodin_homogeneous_generic_all_checked
#print axioms gh_woodin_collapse_generic_all_checked
end UltimateL.Intro.RankMarker
