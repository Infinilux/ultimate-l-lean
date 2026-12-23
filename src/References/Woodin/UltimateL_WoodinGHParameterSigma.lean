import UltimateL_WoodinGHParameterColumn
import UltimateL_WoodinGHParameterPower

/-! The single marked existential over the literal transitive union. Its bounded part has exactly the four parameters R,x,f,g. No chosen graph or code for a name occurs among them. -/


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

variable {U W I Ω θ : M.Domain}

variable (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
variable (un : GhSCSUniverse Z w R f g U)

attribute [local simp] ghDigitTrace_m_freeClosed

set_predicate GhSCSMatrix / ghSCSMatrix_m (E R x f g) in M using Z.1 :=
  ⟪(∀ a ∈ E, a ∈ R) ∧ ghDigitTrace_sat_l(E,R,x,f,g)⟫

noncomputable def ghSCSBody : Formula 1 5 :=
  ghSCSMatrix_m .newest (.bound 1) (.bound 2) (.bound 3) (.bound 4)

noncomputable def ghSCSGoal : Formula 1 4 := .existsE ghSCSBody

theorem gh_scs_body_bounded : ghSCSBody.IsDelta0 :=
  .conj (.forallMem _ (.mem _ _)) (rt_lower_delta_l ..)

theorem gh_scs_body_closed : ghSCSBody.FreeClosed :=
  ghSCSMatrix_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl

def ghSCSEnv (R x f g : M.Domain) : Env M 4 := ⟨fun j => [R,x,f,g].get j,fun _ => R⟩

include Z in
theorem gh_scs_ambient_truth :
    Formula.satisfies (ghSCSEnv (M:=M) R x f g) ghSCSGoal ↔
      ∃ E, M.MemberSubset E R ∧ GhFixedGoal (M:=M) x f g E R := by
  rw [ghSCSGoal,Formula.satisfies_exists_iff]
  exact exists_congr fun E =>
    ghSCSMatrix_sat_l Z ((ghSCSEnv (M:=M) R x f g).push E) .newest (.bound 1) (.bound 2)
      (.bound 3) (.bound 4)

include un in
theorem gh_scs_union_truth (rt : M.mem R U) (xt : M.mem x U) (ft : M.mem f U) (gt : M.mem g U) :
    Formula.satisfies (ghSCSEnv (M:=rt_model_l U ⟨⟨R,rt⟩⟩) ⟨R,rt⟩ ⟨x,xt⟩ ⟨f,ft⟩ ⟨g,gt⟩) ghSCSGoal ↔
      ∃ E, M.mem E U ∧ M.MemberSubset E R ∧ GhFixedGoal (M:=M) x f g E R := by
  let ne : Nonempty {y // M.mem y U} := ⟨⟨R,rt⟩⟩
  let ρ := ghSCSEnv (M:=rt_model_l U ne) ⟨R,rt⟩ ⟨x,xt⟩ ⟨f,ft⟩ ⟨g,gt⟩
  have hit (e : {y // M.mem y U}) :
      Formula.satisfies (ρ.push e) ghSCSBody ↔ M.MemberSubset e.val R ∧ GhFixedGoal (M:=M) x f g e.val R :=
    (rt_model_delta_l (gh_parameter_transitive Z un) ne gh_scs_body_bounded (ρ.push e)).trans
      (ghSCSMatrix_sat_l Z (image_env_l Subtype.val (ρ.push e)) .newest (.bound 1) (.bound 2)
        (.bound 3) (.bound 4))
  rw [ghSCSGoal,Formula.satisfies_exists_iff]
  constructor
  · rintro ⟨e,p⟩
    exact ⟨e.val,e.property,(hit e).mp p⟩
  rintro ⟨E,eu,h⟩
  exact ⟨⟨E,eu⟩,(hit ⟨E,eu⟩).mpr h⟩

theorem gh_scs_sigma_obstruction (gap : GhIndexedGap Z w R θ I x f g) :
    GhPowerGenerated (M:=M) R ∧ Formula.satisfies (ghSCSEnv (M:=M) R x f g) ghSCSGoal ∧
    ∃ U, GhSCSUniverse Z w R f g U ∧ M.TransitiveSet U ∧
      ∃ (rt : M.mem R U) (xt : M.mem x U) (ft : M.mem f U) (gt : M.mem g U),
      (Formula.satisfies (ghSCSEnv (M:=rt_model_l U ⟨⟨R,rt⟩⟩) ⟨R,rt⟩ ⟨x,xt⟩ ⟨f,ft⟩ ⟨g,gt⟩) ghSCSGoal →
        ∃ B, GhTwoSuslin Z w R B ∧ ¬ GhPresented Z w R θ B) := by
  obtain ⟨A,S,ar,seed,all⟩ := gap.generator
  obtain ⟨U,un⟩ := gh_parameter_universe Z gap.real gap.idx
  obtain ⟨rt,xt,ft,gt⟩ := gh_parameter_members Z gap.real gap.idx un gap.xr
  refine ⟨gh_parameter_generated Z ar seed all,(gh_scs_ambient_truth Z).mpr gap.start,U,un,
    gh_parameter_transitive Z un,rt,xt,ft,gt,?_⟩
  intro hit
  obtain ⟨E,eu,er,pass⟩ := (gh_scs_union_truth Z un rt xt ft gt).mp hit
  exact gh_scs_failed_column Z gap un eu er pass

#print axioms gh_scs_body_bounded
#print axioms gh_scs_body_closed
#print axioms gh_scs_ambient_truth
#print axioms gh_scs_union_truth
#print axioms gh_scs_sigma_obstruction
end UltimateL.Intro.RankMarker
