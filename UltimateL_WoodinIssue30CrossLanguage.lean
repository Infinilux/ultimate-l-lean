import UltimateL_WoodinIssue30CrossCountable
/-!
# Issue 30: elementary reflection of the three inputs

The finite letter lift, including the actual function graph and
its range bound, is a set-theoretic condition in the upper model.
The old real domains are computed separately in the two grounds.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.RankMarker
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)


set_predicate Issue30LiftCode / issue30LiftCode_m (w S T J Y) in M using I, Z.1 :=
  ⟪Formula.satisfies_isFunction_iff(J) ∧
    ∀ t ∈ S, ∀ n ∈ w, ∀ x r A R F, Issue30Pack(t,x,r,A,R,F) → Issue30Width(n,x) →
      ∃ s b, s ∈ T ∧ Issue30Pack(s,x,b,A,R,F) ∧
        ∀ i a, entry_sat_l(i,a,r) → ∃ c ∈ Y, entry_sat_l(a,c,J) ∧ entry_sat_l(i,c,b)⟫

set_predicate Issue30RealTree / issue30RealTree_m (w L S R) in M using Z, I, Z.1 :=
  ⟪Issue30TreeBase(w,L,S) ∧ Baire_d(w,R)⟫

variable {N : Structure.{0}} (ZN : N.Models ZF)
  {k : M.Domain → N.Domain} (el : Pe_d (M:=M) (N:=N) k)
include el

theorem issue30_lift_elementary (w S T J Y : M.Domain) :
    Issue30LetterLift Z w S T J Y ↔ Issue30LetterLift ZN (k w) (k S) (k T) (k J) (k Y) := by
  let ρ : Env M 5 := ⟨fun i => [w,S,T,J,Y].get i,fun _ => w⟩
  have law : Issue30LiftCode Z w S T J Y ↔ Issue30LiftCode ZN (k w) (k S) (k T) (k J) (k Y) := by
    apply (issue30LiftCode_sat_l Z ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)).symm.trans
    apply (el _ (issue30LiftCode_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl) ρ).trans
    exact issue30LiftCode_sat_l ZN (image_env_l k ρ) (.bound 0) (.bound 1) (.bound 2)
      (.bound 3) (.bound 4)
  constructor
  · intro t
    obtain ⟨fn,node⟩ := law.mp ⟨t.fn,t.node⟩
    exact ⟨fn,node⟩
  · intro t
    obtain ⟨fn,node⟩ := law.mpr ⟨t.fn,t.node⟩
    exact ⟨fn,node⟩

theorem issue30_real_tree_elementary (w L S R : M.Domain) :
    (Issue30TreeBase Z w L S ∧ Baire_d I w R) ↔
    (Issue30TreeBase ZN (k w) (k L) (k S) ∧ Baire_d (kp_pair_l (ZF.modelsKP ZN)) (k w) (k R)) := by
  let ρ : Env M 4 := ⟨fun i => [w,L,S,R].get i,fun _ => w⟩
  apply (issue30RealTree_sat_l Z ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3)).symm.trans
  apply (el _ (issue30RealTree_m_freeClosed _ _ _ _ rfl rfl rfl rfl) ρ).trans
  exact issue30RealTree_sat_l ZN (image_env_l k ρ) (.bound 0) (.bound 1) (.bound 2) (.bound 3)

theorem issue30_psi_elementary (σ : UnarySchema 1) (θ : UnarySchema 4)
    (p S x f g ξ D : M.Domain) :
    Issue30Psi Z σ θ p S x f g ξ D ↔ Issue30Psi ZN σ θ (k p) (k S) (k x) (k f) (k g) (k ξ) (k D) := by
  let ρ : Env M 7 := ⟨fun i => [p,S,x,f,g,ξ,D].get i,fun _ => p⟩
  apply (issue30Psi_sat_l Z σ θ (ZF.modelsKP Z) ρ (.bound 0) (.bound 1) (.bound 2)
    (.bound 3) (.bound 4) (.bound 5) (.bound 6)).symm.trans
  apply (el _ (issue30Psi_m_freeClosed σ θ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl) ρ).trans
  exact issue30Psi_sat_l ZN σ θ (ZF.modelsKP ZN) (image_env_l k ρ) (.bound 0) (.bound 1)
    (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6)

#print axioms issue30_lift_elementary
#print axioms issue30_real_tree_elementary
#print axioms issue30_psi_elementary
end UltimateL.Intro.WeakCollapse
