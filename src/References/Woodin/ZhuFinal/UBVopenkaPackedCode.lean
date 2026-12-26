import UBVopenkaUnboundedSource
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 1000000

set_predicate VpCodeTuple / vpCodeTuple_m (t a b l z E U) in M :=
  ⟪∃ t1 t2 t3 t4,kpair0_sat_l(t,a,t1) ∧ kpair0_sat_l(t1,b,t2) ∧
    kpair0_sat_l(t2,l,t3) ∧ kpair0_sat_l(t3,z,t4) ∧ kpair0_sat_l(t4,E,U)⟫

include Z in
theorem vp_tuple_exists (a b l z E U : M.Domain) :
    ∃ t,VpCodeTuple t a b l z E U := by
  obtain ⟨t4,t4p⟩ := J.total E U
  obtain ⟨t3,t3p⟩ := J.total z t4
  obtain ⟨t2,t2p⟩ := J.total l t3
  obtain ⟨t1,t1p⟩ := J.total b t2
  obtain ⟨t,tp⟩ := J.total a t1
  exact ⟨t,t1,t2,t3,t4,tp,t1p,t2p,t3p,t4p⟩

include Z in
theorem vp_tuple_unique {t t' a b l z E U : M.Domain}
    (c : VpCodeTuple t a b l z E U) (d : VpCodeTuple t' a b l z E U) : t=t' := by
  obtain ⟨t1,t2,t3,t4,p,p1,p2,p3,p4⟩ := c
  obtain ⟨u1,u2,u3,u4,q,q1,q2,q3,q4⟩ := d
  have eq4 := kpair_unique_l M Z.1 p4 q4
  subst u4
  have eq3 := kpair_unique_l M Z.1 p3 q3
  subst u3
  have eq2 := kpair_unique_l M Z.1 p2 q2
  subst u2
  have eq1 := kpair_unique_l M Z.1 p1 q1
  subst u1
  exact kpair_unique_l M Z.1 p q

include Z in
theorem vp_tuple_decode_unique {t a b l z E U a' b' l' z' E' U' : M.Domain}
    (c : VpCodeTuple t a b l z E U) (d : VpCodeTuple t a' b' l' z' E' U') :
    a=a' ∧ b=b' ∧ l=l' ∧ z=z' ∧ E=E' ∧ U=U' := by
  obtain ⟨t1,t2,t3,t4,p,p1,p2,p3,p4⟩ := c
  obtain ⟨u1,u2,u3,u4,q,q1,q2,q3,q4⟩ := d
  obtain ⟨rfl,rfl⟩ := J.injective p q
  obtain ⟨rfl,rfl⟩ := J.injective p1 q1
  obtain ⟨rfl,rfl⟩ := J.injective p2 q2
  obtain ⟨rfl,rfl⟩ := J.injective p3 q3
  obtain ⟨rfl,rfl⟩ := J.injective p4 q4
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

set_predicate VpCodeAt / vpCodeAt_m (S A w t) in M using Z,Z.1,J :=
  ⟪((∀ y,¬ y ∈ A) ∧ ∀ y,¬ y ∈ t) ∨
    ((∃ y,y ∈ A) ∧ ∃ a b l z E U,
      VpCodeTuple(t,a,b,l,z,E,U) ∧ VpCanonicalCode(S,A,w,a,b,l,z,E,U))⟫

theorem vp_code_at_exists {S A w R : M.Domain}
    (real : Baire_d J w R) (sub : M.MemberSubset A R)
    (ss : ∀ α,M.mem α S → M.IsOrdinal α)
    (φ : Formula 1 2) (closed : φ.FreeClosed)
    (pay : ∀ y,M.mem y R → (M.mem y A ↔ Formula.satisfies
      (⟨fun i=>[S,y].get i,fun _=>S⟩ : Env M 2) (vpPay_m φ))) :
    ∃ t,VpCodeAt Z S A w t := by
  by_cases non : ∃ y,M.mem y A
  · obtain ⟨a,b,l,z,E,U,c,_⟩ := vp_canonical_code_unbounded Z S real sub
      (vp_payoff_od Z S real sub φ closed pay) non ss φ closed pay
    obtain ⟨t,tuple⟩ := vp_tuple_exists Z a b l z E U
    exact ⟨t,.inr ⟨non,a,b,l,z,E,U,tuple,c⟩⟩
  · obtain ⟨t,empty⟩ := KP.exists_empty K
    exact ⟨t,.inl ⟨fun y ya => non ⟨y,ya⟩,empty⟩⟩

theorem vp_code_at_unique {S A w t t' : M.Domain}
    (c : VpCodeAt Z S A w t) (d : VpCodeAt Z S A w t') : t=t' := by
  rcases c with ⟨empty,none⟩|⟨non,a,b,l,z,E,U,tuple,raw⟩
  · rcases d with ⟨_,none'⟩|⟨⟨y,ya⟩,_⟩
    · exact Z.1.eq_of_same_members _ _ fun y => ⟨fun h => (none y h).elim,fun h => (none' y h).elim⟩
    · exact (empty y ya).elim
  · rcases d with ⟨empty,_⟩|⟨_,a',b',l',z',E',U',tuple',raw'⟩
    · obtain ⟨y,ya⟩ := non
      exact (empty y ya).elim
    · obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := vp_canonical_code_unique Z S raw raw'
      exact vp_tuple_unique Z tuple tuple'

#print axioms vp_code_at_exists
#print axioms vp_code_at_unique
end UltimateL.HODSeat.RelativeDegree.Vopenka
