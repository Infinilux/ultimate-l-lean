import UltimateL_WoodinGHParameterColumnLaw
import UltimateL_WoodinGHMartinTwoSuslin

/-! The real subsets belonging to the literal union are exactly Suslin and co-Suslin. Apply the actual Martin theorem to a single edge code and, in the other direction, to the real set itself. -/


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

include real idx ad dc th un in
theorem gh_union_presented_iff (er : M.MemberSubset E R) :
    M.mem E U ↔ GhPresented Z w R θ E :=
  gh_scs_real_sets Z real idx ad dc th un
    (fun _ h => (gh_martin_two_suslin Z real ad dc th h).1) er

include real idx ad dc un in
theorem gh_union_two_suslin_iff :
    M.mem E U ∧ M.MemberSubset E R ↔ GhTwoSuslin Z w R E := by
  obtain ⟨θ,t⟩ := theta_exists Z R
  constructor
  · rintro ⟨eu,er⟩
    exact gh_two_suslin_of_presented Z real ad dc t
      ((gh_union_presented_iff Z real idx ad dc t un er).mp eu)
  intro s
  exact ⟨(gh_union_presented_iff Z real idx ad dc t un s.1).mpr
    (gh_martin_two_suslin Z real ad dc t s).1,s.1⟩

include real idx ad dc un in
theorem gh_union_marked_iff (rt : M.mem R U) (xt : M.mem x U) (ft : M.mem f U) (gt : M.mem g U) :
    Formula.satisfies (ghSCSEnv (M:=rt_model_l U ⟨⟨R,rt⟩⟩) ⟨R,rt⟩ ⟨x,xt⟩ ⟨f,ft⟩ ⟨g,gt⟩) ghSCSGoal ↔
      ∃ E, GhFixedGoal (M:=M) x f g E R ∧ GhTwoSuslin Z w R E := by
  rw [gh_scs_union_truth Z un rt xt ft gt]
  constructor
  · rintro ⟨E,eu,er,p⟩
    exact ⟨E,p,(gh_union_two_suslin_iff Z real idx ad dc un).mp ⟨eu,er⟩⟩
  rintro ⟨E,p,s⟩
  obtain ⟨eu,er⟩ := (gh_union_two_suslin_iff Z real idx ad dc un).mpr s
  exact ⟨E,eu,er,p⟩

theorem gh_gap_refutes_union (gap : GhIndexedGap Z w R θ I x f g) :
    GhPowerGenerated (M:=M) R ∧ Formula.satisfies (ghSCSEnv (M:=M) R x f g) ghSCSGoal ∧
    ∃ U, GhSCSUniverse Z w R f g U ∧ M.TransitiveSet U ∧
      ∃ (rt : M.mem R U) (xt : M.mem x U) (ft : M.mem f U) (gt : M.mem g U),
      ¬ Formula.satisfies (ghSCSEnv (M:=rt_model_l U ⟨⟨R,rt⟩⟩) ⟨R,rt⟩ ⟨x,xt⟩ ⟨f,ft⟩ ⟨g,gt⟩) ghSCSGoal := by
  obtain ⟨gen,start,U,un,tr,rt,xt,ft,gt,ob⟩ := gh_scs_sigma_obstruction Z gap
  refine ⟨gen,start,U,un,tr,rt,xt,ft,gt,?_⟩
  intro h
  obtain ⟨_,s,fail⟩ := ob h
  exact fail (gh_martin_two_suslin Z gap.real gap.ad gap.dc gap.theta s).1

#print axioms gh_union_presented_iff
#print axioms gh_union_two_suslin_iff
#print axioms gh_union_marked_iff
#print axioms gh_gap_refutes_union
end UltimateL.Intro.RankMarker
