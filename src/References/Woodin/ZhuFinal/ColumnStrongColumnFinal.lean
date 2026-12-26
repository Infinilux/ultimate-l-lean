import ColumnNativeSubsetTransfer
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro
open UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 1000000

include Z in
theorem strong_column_existing_seeds {w R o S P c x A B : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (pord : ∀ a,M.mem a P → M.IsOrdinal a)
    (cone : ∀ y,M.mem y R → RelLe (M:=M) o c y → CountedSubsets Z w S P y)
    (xr : M.mem x R) (cx : RelLe (M:=M) o c x)
    (s : Seed (M:=M) S x A) (t : Seed (M:=M) P x B)
    (CW : (relativeModel Z A).Models ZFC) (CQ : (relativeModel Z B).Models ZFC)
    (b : (relativeModel Z B).Domain)
    (first : (relativeModel Z B).IsCardinalSuccessor
      (kp_pair_l (ZF.modelsKP (la_model_zf_l B Z t.transitive))) b
      ⟨w,la_ordinal_l B (ZF.models_kpi_l Z) t.transitive (real.1.isOrdinal K)⟩) :
    RelativeStrongLimitColumn Z S P x := by
  let W := relativeModel Z A
  let Q := relativeModel Z B
  let TW := la_model_zf_l A Z s.transitive
  let VQ := la_model_zf_l B Z t.transitive
  let L := kp_pair_l (ZF.modelsKP VQ)
  let h : FullMap Q M := ⟨Subtype.val,(la_inner_l Z t.transitive).inj,(la_inner_l Z t.transitive).full⟩
  let u : W.Domain := ⟨w,la_ordinal_l A (ZF.models_kpi_l Z) s.transitive (real.1.isOrdinal K)⟩
  let v : Q.Domain := ⟨w,la_ordinal_l B (ZF.models_kpi_l Z) t.transitive (real.1.isOrdinal K)⟩
  have uw : W.IsOmega u := la_omega_l A Z s.transitive real.1
  have vw : Q.IsOmega v := la_omega_l B Z t.transitive real.1
  have ob : M.IsOrdinal b.val := (image_ordinal_kp_iff_l h.map h.inj h.full (ZF.modelsKP VQ) K).mp first.1.1
  let κ : W.Domain := ⟨b.val,la_ordinal_l A (ZF.models_kpi_l Z) s.transitive ob⟩
  have ct : M.CardinalLessOrEqual J κ.val w := first_omega_countable_in_ad CQ Z h real ad dc vw first
  have cover (α D : W.Domain) (aκ : W.mem α κ) (pow : W.IsPowerSetOf D α) :
      ∃ C : Q.Domain,Q.CardinalLessOrEqual L C v ∧ ∀ p,W.mem p D → M.mem p.val C.val := by
    have oα : M.IsOrdinal α.val := ob.mem aκ
    let α0 : Q.Domain := ⟨α.val,la_ordinal_l B (ZF.models_kpi_l Z) t.transitive oα⟩
    have a0b : Q.mem α0 b := aκ
    exact counted_cone_native_power_cover Z real pord cone xr cx s t α D oα pow
      (below_first_omega_countable VQ vw first a0b)
  have uk : W.mem u κ := first.2.1
  exact native_limit_adapter Z real.1 s t CW u κ v b uw uk vw first rfl ct cover
    (counted_cone_native_subset_transfer Z real ad dc pord cone xr cx s t)

include Z in
theorem relative_strong_limit_on_counted_cone {w R o S P c x : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (sord : ∀ a,M.mem a S → M.IsOrdinal a) (pord : ∀ a,M.mem a P → M.IsOrdinal a)
    (cone : ∀ y,M.mem y R → RelLe (M:=M) o c y → CountedSubsets Z w S P y)
    (xr : M.mem x R) (cx : RelLe (M:=M) o c x) :
    RelativeStrongLimitColumn Z S P x := by
  obtain ⟨A,s⟩ := seed_exists Z S x
  obtain ⟨B,t⟩ := seed_exists Z P x
  have CW := ordinal_real_relative_zfc Z real.1 sord (fn0_of_function_l K ((real.2 x).mp xr)) s
  have CQ := ordinal_real_relative_zfc Z real.1 pord (fn0_of_function_l K ((real.2 x).mp xr)) t
  have vw := la_omega_l B Z t.transitive real.1
  obtain ⟨b,first⟩ := first_omega_exists CQ vw
  exact strong_column_existing_seeds Z real ad dc pord cone xr cx s t CW CQ b first

include Z in
theorem strong_columns_positive {w R o S P : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (empty : ∀ z,¬ M.mem z o)
    (sord : ∀ a,M.mem a S → M.IsOrdinal a) (pord : ∀ a,M.mem a P → M.IsOrdinal a)
    (no : ¬ ∃ c,M.mem c R ∧ ∀ x,M.mem x R → RelLe (M:=M) o c x → RelativeIncl (M:=M) R P S x) :
    ∃ G,M.MemberSubset G R ∧ RelPositive R S G ∧ ∀ x,M.mem x G → RelativeStrongLimitColumn Z S P x := by
  obtain ⟨c,cr,cone⟩ := counted_subsets_cone Z real ad dc empty sord no
  obtainₛ G,gr := ⟪x ∈ R | RelLe(o,c,x)⟫
  refine ⟨G,fun x xG=>((gr x).mp xG).1,?_,fun x xG=>relative_strong_limit_on_counted_cone Z real ad dc sord pord cone
    ((gr x).mp xG).1 ((gr x).mp xG).2⟩
  intro d dr
  obtain ⟨y,yr,cy,dy⟩ := rel_le_canonical_pair Z (S:=o) real cr dr
  exact ⟨y,yr,(gr y).mpr ⟨yr,cy⟩,rel_base_mono Z empty dy⟩

#print axioms strong_column_existing_seeds
#print axioms strong_columns_positive
end UltimateL.RouteCol
