import UltimateL_WoodinGHParameterClasses

/-! Steel–Trang carriers with both relations, on all real representatives. The isomorphism runs from the actual quotient onto the transitive carrier. -/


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

set_option maxHeartbeats 5000000 in
set_predicate GhSCSQuotient / ghSCSQuotient_m (w R f g T) in M using Z, Z.1, K, J :=
  ⟪∃ U Q I D B, Formula.satisfies_isTransitive_iff(T) ∧ GhSCSClasses(R,U,Q) ∧
    Formula.satisfies_isBijectionFromTo_iff(I,U,T) ∧ GhParameterTrees(w,R,D) ∧ GhParameterTrees(w,R,B) ∧
    ∀ a b c p q u v, GhCodePair(w,f,g,a,b,c) → rd_entry0_sat_l(a,p,Q) → rd_entry0_sat_l(b,q,Q) →
      rd_entry0_sat_l(p,u,I) → rd_entry0_sat_l(q,v,I) →
      (c ∈ D ↔ GhEqual(p,q)) ∧ (c ∈ B ↔ u ∈ v)⟫

theorem gh_parameter_quotient_iff : GhSCSQuotient Z w R f g T ↔ GhSCSPresentation Z w R f g T := by
  constructor
  · rintro ⟨U,Q,I,D,B,tr,cls,bij,sus,tree,code⟩
    obtain ⟨F,fn,read⟩ := ZF.exists_compositionFunction Z J cls.1 bij.1.1
    refine ⟨F,D,B,tr,fn,?_,sus,tree,?_⟩
    · intro u ut
      obtain ⟨p,pu,pi⟩ := bij.2 u ut
      obtain ⟨a,ar,ap⟩ := cls.2.1 p pu
      exact ⟨a,ar,(read a u).mpr ⟨ar,p,ap,pi⟩⟩
    intro a b c u v pair au bv
    obtain ⟨_,p,ap,pu⟩ := (read a u).mp au
    obtain ⟨_,q,bq,qv⟩ := (read b v).mp bv
    obtain ⟨eq,edge⟩ := code a b c p q u v pair ap bq pu qv
    refine ⟨eq.trans ?_,edge⟩
    constructor
    · rintro rfl
      exact bij.1.1.1.2 p u v pu qv
    rintro rfl
    exact bij.1.2 p q u pu qv
  rintro ⟨F,D,B,tr,fn,onto,sus,tree,code⟩
  obtain ⟨U,Q,I,cls,bij,read⟩ := gh_parameter_classes Z fn onto
  refine ⟨U,Q,I,D,B,tr,cls,bij,sus,tree,?_⟩
  intro a b c p q u v pair ap bq pu qv
  obtain ⟨eq,edge⟩ := code a b c u v pair (read a p u ap pu) (read b q v bq qv)
  refine ⟨eq.trans ?_,edge⟩
  constructor
  · rintro rfl
    exact bij.1.2 p q u pu qv
  rintro rfl
  exact bij.1.1.1.2 p u v pu qv

include real idx in
theorem gh_parameter_quotient (xr : M.mem x R) :
    ∃ T, M.mem R T ∧ M.mem x T ∧ M.mem f T ∧ M.mem g T ∧ GhSCSQuotient Z w R f g T := by
  obtain ⟨T,rt,xt,ft,gt,s⟩ := gh_parameter_presentation Z real idx xr
  exact ⟨T,rt,xt,ft,gt,(gh_parameter_quotient_iff Z).mpr s⟩

include real idx in
theorem gh_parameter_unquotient (s : GhSCSQuotient Z w R f g T) : GhSCSCarrier Z w R f g T := by
  obtain ⟨F,D,B,tr,fn,onto,_,trees,code⟩ := (gh_parameter_quotient_iff Z).mp s
  obtain ⟨P,A,wc,edge,read,sub,law⟩ := gh_parameter_graph Z real idx fn tr onto
  have eq : A = B := by
    apply Z.1.eq_of_same_members
    intro c
    by_cases cr : M.mem c R
    · obtain ⟨a,b,af,bf,pair⟩ := gh_unpair_real Z idx (fn0_of_function_l K ((real.2 c).mp cr))
      obtain ⟨u,_,au⟩ := fn.2.2 a ((real.2 a).mpr (fn0_function_l K af))
      obtain ⟨v,_,bv⟩ := fn.2.2 b ((real.2 b).mpr (fn0_function_l K bf))
      exact (law a b c u v pair au bv).trans (code a b c u v pair au bv).2.symm
    exact iff_of_false (fun h => cr (sub c h)) (fun h => cr (trees.1 c h))
  subst A
  exact ⟨P,F,B,wc,edge,read,trees⟩

#print axioms gh_parameter_quotient_iff
#print axioms gh_parameter_quotient
#print axioms gh_parameter_unquotient
end UltimateL.Intro.RankMarker
