import UltimateL_WoodinGHThetaBound
import UltimateL_Intro_ReflectionSchema

/-! A ZF proof of regularity and real boundedness of Θ under V = L(A,ℝ). -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open InnerModel.Relative
variable {ω R A S θ : M.Domain} (real : Baire_d J ω R)
    (sub : M.MemberSubset A R) (seed : Seed (M := M) A R S)
    (all : ∀ x, La_d S x) (th : Theta J R θ)

include real sub seed all th in
theorem gh_theta_short_bound {γ f : M.Domain} (gt : M.mem γ θ)
    (ff : M.IsSetFunctionFromTo J f γ θ) :
    ∃ l, M.mem l θ ∧ ∀ i v, Rd_entry_d i v f → M.mem v l := by
  by_cases h : ∃ i, M.mem i γ
  · have hit : ∃ e, M.IsSetFunctionFromTo J e R γ ∧ M.IsSetSurjectiveOnto J e R γ :=
      Classical.byContradiction fun no => th.2.2 γ gt ⟨h,no⟩
    obtain ⟨e,ef,onto⟩ := hit
    obtainₛ g,gf,read := ⟪f ∘ e⟫ via ef, ff
    obtain ⟨l,lt,bound⟩ := gh_theta_bound Z real sub seed all th gf
    refine ⟨l,lt,fun i v iv => ?_⟩
    obtain ⟨x,xr,xi⟩ := onto i (ff.input_mem_of_pairMember iv)
    exact bound x v ((read x v).mpr ⟨xr,i,xi,iv⟩)
  · exact ⟨γ,gt,fun i _ iv => (h ⟨i,ff.input_mem_of_pairMember iv⟩).elim⟩

include real sub seed all th in
theorem gh_theta_regular : M.IsRegularCardinal J θ := by
  have lim := gh_theta_limit Z real th
  refine ⟨⟨lim.1,?_⟩,lim.hasCofinalOrdinalSequence_self Z J,?_⟩
  · rintro γ gt ⟨f,ff,onto⟩
    obtain ⟨l,lt,small⟩ := gh_theta_short_bound Z real sub seed all th gt ff.1
    obtain ⟨i,_,il⟩ := onto l lt
    exact KP.mem_irrefl_d K l (small i l il)
  · rintro γ ⟨f,cf⟩
    rcases KP.ordinal_trichotomy_l K lim.1 cf.2.1.1.1.1 with eq | kg | gt
    · exact .inl eq
    · exact .inr kg
    obtain ⟨l,lt,small⟩ := gh_theta_short_bound Z real sub seed all th gt cf.isSetFunctionFromTo
    obtain ⟨X,ran,un⟩ := cf.2.2.1.2.2
    obtain ⟨v,vx,lv⟩ := (un l).mp lt
    obtain ⟨i,iv⟩ := (ran v).mp vx
    exact (KP.mem_irrefl_d K l ((lim.1.mem lt).transitive v (small i v iv) l lv)).elim

set_predicate GhThetaRegular / ghThetaRegular_m () bound in M using Z.1, J, K :=
  ⟪∀ w R A S p θ, baire_sat_l(w,R) → A ⊆ R → pair_sat_l(p,A,R) → tc_sat_l(p,S) →
    (∀ x, la_sat_l(S,x)) → Theta(R,θ) → Formula.satisfies_isRegularCardinal_iff(θ) ∧
    ∀ D, Formula.satisfies_isFunctionFromTo_iff(D,R,θ) →
      ∃ l ∈ θ, ∀ x i, rd_entry0_sat_l(x,i,D) → i ∈ l⟫

noncomputable def ghThetaRegularSentence : Sentence :=
  Sentence.ofFormula ghThetaRegular_m ghThetaRegular_m_freeClosed

theorem gh_theta_regular_derivation : Derives ZF ghThetaRegularSentence := by
  apply FirstOrderSemantics.complete_l (complete_ext .extensionality)
  intro V C f
  apply (ghThetaRegular_sat_l C (⟨Fin.elim0,f⟩ : Env V 0)).mpr
  intro w R A S p θ real sub pair tc all th
  have t : Seed (M := V) A R S := ⟨p,pair,tc⟩
  exact ⟨gh_theta_regular C real sub t all th,fun _ => gh_theta_bound C real sub t all th⟩

#print axioms gh_theta_short_bound
#print axioms gh_theta_regular
#print axioms gh_theta_regular_derivation
end UltimateL.Intro.RankMarker
