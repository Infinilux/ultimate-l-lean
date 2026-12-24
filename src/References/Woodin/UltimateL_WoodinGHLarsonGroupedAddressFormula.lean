import UltimateL_WoodinGHLarsonGroupedAddresses

/-! A literal set-theoretic formula for the unique canonical address
data. The one-object output can be used in model-internal Replacement. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhLarsonAddressData_d / ghLarsonAddressData_m (δ X Es R F Q θ inv) in M using Z,J,Z.1 :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(F,X,δ) ∧
    (∀ x i, rd_entry0_sat_l(x,i,F) ↔ x ∈ X ∧ GhLarsonFirstPosition(Es,δ,x,i)) ∧
    (Formula.satisfies_isRelation_iff(Q) ∧ (∀ a b, rd_entry0_sat_l(a,b,Q) → a ∈ X ∧ b ∈ X)) ∧
    Formula.satisfies_isSetCodedWellOrder_iff(Q,X) ∧
    (∀ a b i j, rd_entry0_sat_l(a,i,F) → rd_entry0_sat_l(b,j,F) →
      (rd_entry0_sat_l(a,b,Q) ↔ i ∈ j ∨
        (Formula.satisfies_extensionalEq_iff_eq(i,j) ∧ rd_entry0_sat_l(a,b,R)))) ∧
    Formula.satisfies_isOrdinal_iff(θ) ∧ θ ⊆ δ ∧ Formula.satisfies_isBijectionFromTo_iff(inv,θ,X) ∧
    (∀ i j x y, rd_entry0_sat_l(i,x,inv) → rd_entry0_sat_l(j,y,inv) →
      (rd_entry0_sat_l(x,y,Q) ↔ i ∈ j))⟫

theorem gh_larson_address_data_iff {δ X Es R F Q θ inv : M.Domain} :
    GhLarsonAddressData_d Z δ X Es R F Q θ inv ↔ GhLarsonAddressData Z δ X Es R F Q θ inv := by
  constructor
  · rintro ⟨pf,pr,onQ,wQ,qr,o,b,bi,br⟩
    exact ⟨pf,pr,onQ,wQ,qr,o,b,bi,br⟩
  · intro d
    exact ⟨d.positionFn,d.positionRead,d.groupOn,d.groupWell,d.groupRead,d.ordinal,d.bound,d.inverse,d.inverseRead⟩

set_predicate GhLarsonAddressValue / ghLarsonAddressValue_m (δ X Es R t) in M using Z :=
  ⟪∃ F Q θ inv u v, GhLarsonAddressData_d(δ,X,Es,R,F,Q,θ,inv) ∧
    kpair0_sat_l(t,F,u) ∧ kpair0_sat_l(u,Q,v) ∧ kpair0_sat_l(v,θ,inv)⟫

theorem gh_larson_address_value_exists_unique {w δ X Es R : M.Domain}
    (hw : M.IsOmega w) (card : M.IsCardinal J δ) (wd : M.mem w δ)
    (syntaxWO : M.IsSetCodedWellOrder J R X) (family : GhLarsonEnumerationFamily Z Es X δ)
    (smallFamily : ∃ γ, M.mem γ δ ∧ M.CardinalLessOrEqual J Es γ) :
    ∃ t, GhLarsonAddressValue Z δ X Es R t ∧
      ∀ t', GhLarsonAddressValue Z δ X Es R t' → t'=t := by
  obtain ⟨F,Q,θ,inv,a⟩ := gh_larson_canonical_address_data Z hw card wd syntaxWO family smallFamily
  obtain ⟨v,pv⟩ := J.total θ inv
  obtain ⟨u,pu⟩ := J.total Q v
  obtain ⟨t,pt⟩ := J.total F u
  refine ⟨t,⟨F,Q,θ,inv,u,v,(gh_larson_address_data_iff Z).mpr a,pt,pu,pv⟩,?_⟩
  rintro t' ⟨F',Q',θ',inv',u',v',b,pt',pu',pv'⟩
  obtain ⟨fEq,qEq,thEq,invEq⟩ := gh_larson_canonical_address_data_unique Z (a:=a)
    ((gh_larson_address_data_iff Z).mp b)
  subst F'
  subst Q'
  subst θ'
  subst inv'
  have ve := J.unique pv' pv
  subst v'
  have ue := J.unique pu' pu
  subst u'
  exact J.unique pt' pt

#print axioms gh_larson_address_data_iff
#print axioms gh_larson_address_value_exists_unique
end UltimateL.Intro.RankMarker
