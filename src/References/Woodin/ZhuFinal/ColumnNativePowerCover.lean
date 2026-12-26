import ColumnNativeLimitAdapter
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro
open UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 1000000

include Z in
theorem zero_power_cover {W Q : Structure.{0}} (_TW : W.Models ZF) (VQ : Q.Models ZF)
    (e : FullMap W M) (h : FullMap Q M) {α P : W.Domain} {v : Q.Domain}
    (pow : W.IsPowerSetOf P α) (vw : Q.IsOmega v)
    (no : ∀ a,¬ M.mem a (e.map α)) :
    ∃ C : Q.Domain,Q.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP VQ)) C v ∧
      ∀ p,W.mem p P → M.mem (e.map p) (h.map C) := by
  let L := kp_pair_l (ZF.modelsKP VQ)
  obtain ⟨z,ze,zw⟩ := vw.1.1
  obtain ⟨C,cr⟩ := KP.exists_singleton (ZF.modelsKP VQ) z
  have cc : Q.CardinalLessOrEqual L C v := ZF.finite_countable_l L VQ vw (by
    obtain ⟨d,de⟩ := KP.exists_empty (ZF.modelsKP VQ)
    exact ZF.finite_insert_l L VQ vw (ZF.finite_empty_l L VQ vw de)
      (fun a=>(cr a).trans ⟨Or.inr,fun h=>h.elim (fun h=>(de a h).elim) id⟩))
  have zm : ∀ x,¬ M.mem x (h.map z) := by
    intro x xz
    obtain ⟨y,yz,_⟩ := (h.full z x).mp xz
    exact ze y yz
  refine ⟨C,cc,?_⟩
  intro p pp
  have pm : ∀ a,¬ M.mem a (e.map p) := by
    intro a ap
    obtain ⟨a',a'p,rfl⟩ := (e.full p a).mp ap
    exact no _ (e.mem.mpr ((pow p).mp pp a' a'p))
  have eq := Z.1.eq_of_same_members (e.map p) (h.map z) (fun a=>iff_of_false (pm a) (zm a))
  exact eq.symm ▸ h.mem.mpr ((cr z).mpr rfl)

include Z in
theorem counted_cone_native_power_cover {w R o S P c x A B : M.Domain}
    (real : Baire_d J w R) (pord : ∀ a,M.mem a P → M.IsOrdinal a)
    (cone : ∀ y,M.mem y R → RelLe (M:=M) o c y → CountedSubsets Z w S P y)
    (xr : M.mem x R) (cx : RelLe (M:=M) o c x)
    (s : Seed (M:=M) S x A) (t : Seed (M:=M) P x B)
    (α D : (relativeModel Z A).Domain) (oα : M.IsOrdinal α.val)
    (pow : (relativeModel Z A).IsPowerSetOf D α)
    (ct : (relativeModel Z B).CardinalLessOrEqual
        (kp_pair_l (ZF.modelsKP (la_model_zf_l B Z t.transitive)))
        ⟨α.val,la_ordinal_l B (ZF.models_kpi_l Z) t.transitive oα⟩
        ⟨w,la_ordinal_l B (ZF.models_kpi_l Z) t.transitive (real.1.isOrdinal K)⟩) :
    ∃ C : (relativeModel Z B).Domain,
      (relativeModel Z B).CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (la_model_zf_l B Z t.transitive))) C
        ⟨w,la_ordinal_l B (ZF.models_kpi_l Z) t.transitive (real.1.isOrdinal K)⟩ ∧
      ∀ p,(relativeModel Z A).mem p D → M.mem p.val C.val := by
  let W := relativeModel Z A
  let Q := relativeModel Z B
  let TW := la_model_zf_l A Z s.transitive
  let VQ := la_model_zf_l B Z t.transitive
  let e : FullMap W M := ⟨Subtype.val,(la_inner_l Z s.transitive).inj,(la_inner_l Z s.transitive).full⟩
  let h : FullMap Q M := ⟨Subtype.val,(la_inner_l Z t.transitive).inj,(la_inner_l Z t.transitive).full⟩
  by_cases ne : ∃ a,M.mem a α.val
  · obtain ⟨C,cc,cp⟩ := power_cover_on_counted_cone Z real pord cone xr cx s t oα ne ct
    exact ⟨C,cc,fun p pp=>cp p.val p.property ((image_subset_iff_l e.map e.inj e.full).mpr ((pow p).mp pp))⟩
  · exact zero_power_cover Z TW VQ e h pow (la_omega_l B Z t.transitive real.1) (fun a aa=>ne ⟨a,aa⟩)

#print axioms counted_cone_native_power_cover
end UltimateL.RouteCol
