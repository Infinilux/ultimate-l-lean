import UltimateL_Intro_TailColor
import UltimateL_WoodinGHLarsonWellorderedReals
import YesMetaZFC.SetTheory.Card.BoundedComparison
import YesMetaZFC.SetTheory.Card.PowerBound

/-! A countable family of indices codes its genuine internal subsets
by actual reals. This applies to a fibre's smaller powerset, not just
the whole ambient powerset of the same set. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive
open UltimateL.Intro.Category
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

include Z in
theorem gh_larson_subsets_of_omega_into_reals {w R P : M.Domain}
    (real : Baire_d J w R) (sub : ∀ p, M.mem p P → M.MemberSubset p w) :
    M.CardinalLessOrEqual J P R := by
  obtain ⟨o,empty,ow⟩ := real.1.1.1
  obtain ⟨e,step,ew⟩ := real.1.1.2 o ow
  have ne : o ≠ e := fun eq => empty o (eq.symm ▸ step.predecessor_mem)
  obtainₛ (point) f,ff,read := ⟪p ∈ P ↦ x ∈ R | Char(w,o,e,p,x)⟫ using J
  case value =>
    intro p _
    obtain ⟨x,hx⟩ := char_exists Z ow ew p
    exact ⟨x,(real.2 x).mpr (fn0_function_l K hx.1),hx,fun _ ha => Char.unique Z hx ha⟩
  refine ⟨f,ff,?_⟩
  intro p q x px qx
  obtain ⟨pp,hp⟩ := (read p x).mp px
  obtain ⟨qp,hq⟩ := (read q x).mp qx
  apply Z.1.eq_of_same_members p q
  intro i
  constructor
  · intro ip
    have iw := sub p pp i ip
    exact (hq.digit ne iw).mp ((hp.digit ne iw).mpr ip)
  · intro iq
    have iw := sub q qp i iq
    exact (hp.digit ne iw).mp ((hq.digit ne iw).mpr iq)

include Z in
theorem gh_larson_thin_power_into_reals {w R X P : M.Domain}
    (real : Baire_d J w R) (count : M.CardinalLessOrEqual J X w)
    (sub : ∀ p, M.mem p P → M.MemberSubset p X) :
    M.CardinalLessOrEqual J P R := by
  obtain ⟨A,ap⟩ := ZF.exists_powerSet Z X
  obtain ⟨B,bp⟩ := ZF.exists_powerSet Z w
  obtain ⟨f,ff⟩ := count
  obtain ⟨_,pA⟩ := ZF.exists_inclusionInjection Z J fun p pp => (ap p).mpr (sub p pp)
  obtain ⟨_,bR⟩ := gh_larson_subsets_of_omega_into_reals Z real fun b bb => (bp b).mp bb
  obtain ⟨_,ab⟩ := ZF.power_injection_l J Z ap bp ff
  obtain ⟨_,pb⟩ := ZF.exists_compositionInjection Z J pA ab
  exact ZF.exists_compositionInjection Z J pb bR

include Z in
theorem gh_larson_thin_power_countable {w R X P θ : M.Domain}
    (real : Baire_d J w R) (count : M.CardinalLessOrEqual J X w)
    (sub : ∀ p, M.mem p P → M.MemberSubset p X)
    (ord : M.IsOrdinal θ) (well : M.CardinalLessOrEqual J P θ)
    (small : ∀ A α, M.IsOrdinal α → M.CardinalLessOrEqual J A α →
      M.CardinalLessOrEqual J A R → M.CardinalLessOrEqual J A w) :
    M.CardinalLessOrEqual J P w :=
  small P θ ord well (gh_larson_thin_power_into_reals Z real count sub)

include Z in
theorem gh_larson_AD_wellorderable_real_codes_countable
    {w R X α : M.Domain} (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (ord : M.IsOrdinal α) (wo : M.CardinalLessOrEqual J X α)
    (rc : M.CardinalLessOrEqual J X R) : M.CardinalLessOrEqual J X w := by
  obtain ⟨ν,_,card,bijection⟩ := ZF.bounded_cardinal_l J Z ord wo
  obtain ⟨_,realcode⟩ := rc
  obtain ⟨_,inj⟩ := ZF.exists_compositionInjection Z J bijection.1 realcode
  obtain ⟨_,toω⟩ := gh_larson_ordinal_real_code_countable Z real ad dc card.1 inj
  obtain ⟨_,inv⟩ := ZF.exists_inverseBijection Z J bijection
  exact ZF.exists_compositionInjection Z J inv.1 toω

include Z in
theorem gh_larson_AD_iterated_thin_power_countable
    {w R X P Q a b c : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (xr : M.CardinalLessOrEqual J X R)
    (oa : M.IsOrdinal a) (ob : M.IsOrdinal b) (oc : M.IsOrdinal c)
    (xw : M.CardinalLessOrEqual J X a)
    (pw : M.CardinalLessOrEqual J P b) (qw : M.CardinalLessOrEqual J Q c)
    (px : ∀ p, M.mem p P → M.MemberSubset p X)
    (qp : ∀ q, M.mem q Q → M.MemberSubset q P) :
    M.CardinalLessOrEqual J Q w := by
  have tiny A α oa' aw' ar' := gh_larson_AD_wellorderable_real_codes_countable Z
    (X:=A) (α:=α) real ad dc oa' aw' ar'
  have Xw := tiny X a oa xw xr
  have Pw := gh_larson_thin_power_countable Z real Xw px ob pw tiny
  exact gh_larson_thin_power_countable Z real Pw qp oc qw tiny

#print axioms gh_larson_subsets_of_omega_into_reals
#print axioms gh_larson_thin_power_into_reals
#print axioms gh_larson_thin_power_countable
#print axioms gh_larson_AD_wellorderable_real_codes_countable
#print axioms gh_larson_AD_iterated_thin_power_countable
end UltimateL.Intro.RankMarker
