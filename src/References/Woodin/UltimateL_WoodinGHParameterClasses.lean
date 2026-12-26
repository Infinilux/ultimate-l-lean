import UltimateL_WoodinGHParameterEquality

/-! Replace the real names of each value by its full nonempty fiber. This constructs the quotient as a set of actual equivalence classes, without choosing representatives. -/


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

set_predicate GhSCSClasses / ghSCSClasses_m (R U Q) in M using Z.1, J :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(Q,R,U) ∧ Formula.satisfies_isSurjectiveOnto_iff(Q,R,U) ∧
    ∀ a p, rd_entry0_sat_l(a,p,Q) → ∀ b, b ∈ p ↔ rd_entry0_sat_l(b,p,Q)⟫

include Z in
set_option maxHeartbeats 3300000 in
theorem gh_parameter_classes (fn : M.IsSetFunctionFromTo J F R T)
    (onto : M.IsSetSurjectiveOnto J F R T) :
    ∃ U Q I, GhSCSClasses Z R U Q ∧ M.IsSetBijectionFromTo J I U T ∧
      ∀ a p u, Rd_entry_d a p Q → Rd_entry_d p u I → Rd_entry_d a u F := by
  obtainₛ U,ran,G,gf,read := ⟪u ∈ T ↦ p | ∀ b, b ∈ p ↔ b ∈ R ∧ rd_entry0_sat_l(b,u,F)⟫ using J
  case total =>
    intro u _
    obtainₛ p,law := ⟪b ∈ R | rd_entry0_sat_l(b,u,F)⟫
    exact ⟨p,law⟩
  case unique =>
    intro u _ p q h k
    exact Z.1.eq_of_same_members p q fun b => (h b).trans (k b).symm
  have bij : M.IsSetBijectionFromTo J G T U := by
    refine ⟨⟨gf,?_⟩,?_⟩
    · intro u v p up vp
      obtain ⟨ut,one⟩ := (read u p).mp up
      obtain ⟨a,ar,au⟩ := onto u ut
      have av := (((read v p).mp vp).2 a).mp ((one a).mpr ⟨ar,au⟩)
      exact fn.1.2 a u v au av.2
    intro p pu
    obtain ⟨u,ut,law⟩ := (ran p).mp pu
    exact ⟨u,ut,(read u p).mpr ⟨ut,law⟩⟩
  obtain ⟨I,inv,flip⟩ := ZF.exists_inverseBijectionWithPairs Z J bij
  obtain ⟨Q,qf,comp⟩ := ZF.exists_compositionFunction Z J fn gf
  refine ⟨U,Q,I,⟨qf,?_,?_⟩,inv,?_⟩
  · intro p pu
    obtain ⟨u,ut,up⟩ := bij.2 p pu
    obtain ⟨a,ar,au⟩ := onto u ut
    exact ⟨a,ar,(comp a p).mpr ⟨ar,u,au,up⟩⟩
  · intro a p ap b
    obtain ⟨_,u,_,up⟩ := (comp a p).mp ap
    refine (((read u p).mp up).2 b).trans ?_
    constructor
    · exact fun h => (comp b p).mpr ⟨h.1,u,h.2,up⟩
    intro bp
    obtain ⟨br,v,bv,vp⟩ := (comp b p).mp bp
    obtain rfl := bij.1.2 u v p up vp
    exact ⟨br,bv⟩
  intro a p u ap pu
  obtain ⟨_,v,av,vp⟩ := (comp a p).mp ap
  obtain rfl := bij.1.2 u v p ((flip p u).mp pu) vp
  exact av

#print axioms gh_parameter_classes
end UltimateL.Intro.RankMarker
