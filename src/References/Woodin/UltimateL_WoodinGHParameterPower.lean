import UltimateL_WoodinGHStrict
import UltimateL_WoodinGHShortCutFamily

/-! The power set used to generate the relative universe is the one computed by that universe. The argument works for any transitive seed containing all its subsets of the reals. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax
variable {w R X Y T L V A B C D E F G H P Q S a b c d e f g h i j k l m n o p q r s t u v x y z
  a' b' c' x' y' u' v' z' : M.Domain}
variable (hw : M.IsOmega w) (real : Baire_d J w R) (idx : Kc_index_d J w f g)

set_predicate GhPowerGenerated / ghPowerGenerated_m (R) in M using Z.1, J, K :=
  ⟪∀ P T, Formula.satisfies_isPowerSet_iff(P,R) → Formula.satisfies_isTransitive_iff(T) →
    P ⊆ T → ∀ x, la_sat_l(T,x)⟫

include Z in
theorem gh_parameter_generated (sub : M.MemberSubset A R) (s : Seed (M:=M) A R S)
    (all : ∀ x, La_d S x) : GhPowerGenerated (M:=M) R := by
  intro P T pow tr pt x
  have rt := pt R ((pow R).mpr (fun _ => id))
  have at' := pt A ((pow A).mpr sub)
  let N := relativeModel Z T
  let W := la_model_zf_l T Z tr
  have inj := la_inner_l Z tr
  have inside y (yt : M.mem y T) : La_d T y :=
    la_transitive_l T (ZF.models_kpi_l Z) tr (la_seed_l T (ZF.models_kpi_l Z)) yt
  obtain ⟨S',s'⟩ := seed_exists W (⟨A,inside A at'⟩ : N.Domain) (⟨R,inside R rt⟩ : N.Domain)
  have eq : S'.val = S := (s'.image Z W inj).unique Z s
  exact la_seed_mono_l Z tr (eq ▸ S'.property) (all x)

theorem gh_relative_power_generated : GhForRelative fun {L} _ R => GhPowerGenerated (M:=L) R := by
  intro V C _ _ w R A S _ sub _ t
  let D := ZFC.models_zf_l C
  let B := la_model_zf_l S D t.transitive
  let L := relativeModel D S
  let a : L.Domain := ⟨A,t.contains_left D⟩
  let U := t.real D
  obtain ⟨s,hs⟩ := seed_exists B a U
  apply gh_parameter_generated B (A:=a) (R:=U) (fun y hy => sub y.val hy) hs
  have eqs : s.val = S := (hs.image D B (la_inner_l D t.transitive)).unique D t
  have id : s = (⟨S,la_seed_l S (ZF.models_kpi_l D)⟩ : L.Domain) := Subtype.ext eqs
  rw [id]
  exact la_model_all_l D t.transitive

set_predicate GhPowerGeneration / ghPowerGeneration_m () bound in M using Z, Z.1, J, K :=
  ⟪∀ A R S p, A ⊆ R → pair_sat_l(p,A,R) → tc_sat_l(p,S) →
    (∀ x, la_sat_l(S,x)) → GhPowerGenerated(R)⟫

noncomputable def ghPowerGenerationSentence : Sentence :=
  Sentence.ofFormula ghPowerGeneration_m ghPowerGeneration_m_freeClosed

theorem gh_power_generation_derivation : Derives ZF ghPowerGenerationSentence := by
  apply FirstOrderSemantics.complete_l (complete_ext .extensionality)
  intro M Z env
  apply (ghPowerGeneration_sat_l Z (⟨Fin.elim0,env⟩ : Env M 0)).mpr
  intro A R S p sub pair tc all
  exact gh_parameter_generated Z sub ⟨p,pair,tc⟩ all

#print axioms gh_parameter_generated
#print axioms gh_relative_power_generated
#print axioms gh_power_generation_derivation
end UltimateL.Intro.RankMarker
