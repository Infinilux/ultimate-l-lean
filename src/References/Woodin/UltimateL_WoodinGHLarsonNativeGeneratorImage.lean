import UltimateL_WoodinGHLarsonNativeAddresses

/-! When the native model for the address construction is the actual
relative model L[S,z], its generator premise and the absoluteness of
the original S-membership relation follow from the same Jensen seeds. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "Kpi" => ZF.models_kpi_l Z

include Z in
theorem gh_larson_la_full_iff {L : Structure.{0}} (Zl : L.Models ZF)
    {j : L.Domain → M.Domain} (im : Im_d j) (B a : L.Domain) : La_d B a ↔ La_d (j B) (j a) := by
  constructor
  · rintro ⟨α,U,⟨ord,lev⟩,au⟩
    have ordM : M.IsOrdinal (j α) := (image_ordinal_kp_iff_l j im.inj im.full (ZF.modelsKP Zl) K).mp ord
    exact ⟨j α,j U,⟨ordM,ja_value_image_l j im.inj im.full lev⟩,im.mem_l.mpr au⟩
  · rintro ⟨α,U,⟨ord,lev⟩,au⟩
    obtain ⟨α',rfl⟩ := im.ord α ord
    have ord' := (image_ordinal_kp_iff_l j im.inj im.full (ZF.modelsKP Zl) K).mpr ord
    obtain ⟨U',lev'⟩ := ja_value_exists_l B (ZF.models_kpi_l Zl) α'
    have eq := ja_value_unique_l (j B) Kpi (ja_value_image_l j im.inj im.full lev') lev
    exact ⟨α',U',⟨ord',lev'⟩,im.mem_l.mp (eq.symm ▸ au)⟩

theorem gh_larson_native_la_absolute {T : M.Domain} (tr : M.TransitiveSet T)
    (B a : (relativeModel Z T).Domain) : La_d B a ↔ La_d B.val a.val :=
  gh_larson_la_full_iff Z (la_model_zf_l T Z tr) (la_inner_l Z tr) B a

include Z in
theorem gh_larson_native_sin_absolute {T : M.Domain} (tr : M.TransitiveSet T)
    (S y a : (relativeModel Z T).Domain) : GhSIn S y a ↔ GhSIn S.val y.val a.val := by
  let L := relativeModel Z T
  let Zl : L.Models ZF := la_model_zf_l T Z tr
  obtain ⟨B,b⟩ := seed_exists Zl S y
  have bb : Seed (M:=M) S.val y.val B.val := by
    obtain ⟨p,hp,tc⟩ := b
    have full := la_full_l T Kpi tr
    exact ⟨p.val,image_pair_l Subtype.val full hp,
      tc.image_l (ZF.models_kpi_l Zl) Kpi Subtype.val (fun _ _ eq => Subtype.ext eq) full⟩
  exact (gh_s_in_iff Zl b).trans ((gh_larson_native_la_absolute Z tr B a).trans (gh_s_in_iff Z bb).symm)

include Z in
theorem gh_larson_native_model_generates {S y T : M.Domain} (seed : Seed (M:=M) S y T)
    (S₀ y₀ : (relativeModel Z T).Domain) (sameS : S₀.val=S) (sameY : y₀.val=y) :
    GhLarsonNativeGenerator S₀ y₀ := by
  intro a
  apply (gh_larson_native_sin_absolute Z seed.transitive S₀ y₀ a).mpr
  rw [sameS,sameY]
  exact (gh_s_in_iff Z seed).mpr a.property

include Z in
theorem gh_larson_native_generators_are_same_degree {S z T : M.Domain} (seed : Seed (M:=M) S z T)
    (S₀ y : (relativeModel Z T).Domain) (sameS : S₀.val=S) :
    GhLarsonNativeGenerator S₀ y ↔ GhSIn S z y.val ∧ GhSIn S y.val z := by
  obtain ⟨_,zT⟩ := gh_s_seed_names Z seed
  let z₀ : (relativeModel Z T).Domain := ⟨z,zT⟩
  constructor
  · intro gen
    refine ⟨(gh_s_in_iff Z seed).mpr y.property,?_⟩
    have hz := (gh_larson_native_sin_absolute Z seed.transitive S₀ y z₀).mp (gen z₀)
    rw [sameS] at hz
    exact hz
  · rintro ⟨_,zy⟩ a
    apply (gh_larson_native_sin_absolute Z seed.transitive S₀ y a).mpr
    rw [sameS]
    exact gh_s_in_trans Z ((gh_s_in_iff Z seed).mpr a.property) zy

include Z in
theorem gh_larson_local_model_zfc {w κ S z T : M.Domain}
    (ow : M.IsOmega w) (oκ : M.IsOrdinal κ) (Sκ : M.MemberSubset S κ)
    (real : Fn0_d w w z) (seed : Seed (M:=M) S z T) : (relativeModel Z T).Models ZFC := by
  let L := relativeModel Z T
  let Zl : L.Models ZF := la_model_zf_l T Z seed.transitive
  let w₀ : L.Domain := ⟨w,la_ordinal_l T Kpi seed.transitive (ow.isOrdinal K)⟩
  let κ₀ : L.Domain := ⟨κ,la_ordinal_l T Kpi seed.transitive oκ⟩
  obtain ⟨ST,zT⟩ := gh_s_seed_names Z seed
  let S₀ : L.Domain := ⟨S,ST⟩
  let z₀ : L.Domain := ⟨z,zT⟩
  have wo : L.IsOmega w₀ := la_omega_l T Z seed.transitive ow
  have κo : L.IsOrdinal κ₀ := (image_ordinal_kp_iff_l Subtype.val (fun _ _ _ => Subtype.ext ‹_›)
    (la_full_l T Kpi seed.transitive) (ZF.modelsKP Zl) K).mpr oκ
  have real₀ : Fn0_d w₀ w₀ z₀ := fn0_of_function_l (ZF.modelsKP Zl)
    ((la_function_l T Z seed.transitive w₀ w₀ z₀).mpr (fn0_function_l K real))
  exact gh_larson_native_generator_zfc Zl (S:=S₀) wo κo (fun a h => Sκ a.val h) real₀
    (gh_larson_native_model_generates Z seed S₀ z₀ rfl rfl)

#print axioms gh_larson_la_full_iff
#print axioms gh_larson_native_la_absolute
#print axioms gh_larson_native_sin_absolute
#print axioms gh_larson_native_model_generates
#print axioms gh_larson_native_generators_are_same_degree
#print axioms gh_larson_local_model_zfc
end UltimateL.Intro.RankMarker
