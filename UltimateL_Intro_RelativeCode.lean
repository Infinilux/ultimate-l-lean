import UltimateL_Intro_NestedJensen

/-!
# A real from two ordinal codes and one fixed parameter

The class used in the construction is the actual internal L(A,ℝ),
not a supplied family of evaluation predicates.  Parameter p is the
ordered pair (ℝ,Γ); the ordinal slots are a local OD code and a Θ.
-/

namespace UltimateL.Intro.RelativeCode
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}

variable (Z : M.Models ZF)
set_predicate Header / header_m (p x R Γ A T) in M using Z.1 :=
  ⟪kpair0_sat_l(p,R,Γ) ∧ x ∈ R ∧ A ∈ Γ ∧ ∃ h, pair_sat_l(h,A,R) ∧ tc_sat_l(h,T)⟫

noncomputable def goal : Formula 1 4 :=
  .conj (theta_m (.bound 0) (.bound 1))
    (od_eval_m (𝒞 := kpair_convention_l) (.bound 2) (.bound 3))

theorem goal_closed : goal.FreeClosed :=
  ⟨theta_m_freeClosed _ _ rfl rfl, od_eval_m_freeClosed _ _ rfl rfl⟩

/-- At the innermost binder the variables are T,A,Γ,R,x,p,q,θ. -/
def args (i : Fin 4) : Term 8 :=
  [.bound 3, .bound 7, .bound 6, .bound 4].get i

noncomputable def test : Formula 1 8 := rel jensenClass goal .newest args

theorem test_closed : test.FreeClosed :=
  rel_closed jensenClass goal goal_closed _ _ rfl
    (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))))

noncomputable def formula : BinarySchema 2 :=
  ⟨closedₛ[⟨header_m_freeClosed _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl, test_closed⟩]
    .existsE (.existsE (.existsE (.existsE (.conj
      (header_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest) test))))⟩

def Local (ρ : Env M 2) (p x R Γ A T : M.Domain) : Prop :=
  Formula.satisfies ((((((ρ.push p).push x).push R).push Γ).push A).push T) test

include Z in
theorem read (ρ : Env M 2) (p x : M.Domain) :
    formula.denote ρ p x ↔
      ∃ R Γ A T, Header (M := M) p x R Γ A T ∧ Local ρ p x R Γ A T := by
  simp only [formula, schema_eval, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
    header_sat_l Z]
  rfl

theorem local_iff (ZN : N.Models ZF) {ρ : Env M 2} {p x R Γ A T : M.Domain}
    {f : N.Domain → M.Domain} (cls : ClassMap jensenClass T f)
    {r β c z : N.Domain} (Rr : f r = R) (θβ : f β = ρ.bound 1) (qc : f c = ρ.bound 0)
    (xz : f z = x) :
    Local ρ p x R Γ A T ↔ Theta (kp_pair_l (ZF.modelsKP ZN)) r β ∧
      Od_eval_d (kp_pair_l (ZF.modelsKP ZN)) c z := by
  let η : Env N 4 := ⟨fun i => [r, β, c, z].get i, fun _ => r⟩
  refine (cls.rel_sat goal goal_closed .newest args _ η rfl
    (Fin.cases Rr.symm (Fin.cases θβ.symm (Fin.cases qc.symm
      (Fin.cases xz.symm (fun i => i.elim0)))))).trans ?_
  exact and_congr (theta_sat_l _ ZN.1 η (.bound 0) (.bound 1))
    (od_eval_sat_l _ ZN.1 η (.bound 2) (.bound 3))

end UltimateL.Intro.RelativeCode
