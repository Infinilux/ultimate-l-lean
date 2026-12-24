import UltimateL_WoodinGHLarsonSmallCollapseActual
import UltimateL_WoodinGHLarsonSmallCollapseCommon
import UltimateL_WoodinGHLarsonSmallCollapsePower
import UltimateL_WoodinGHLarsonBaireJoin
import UltimateL_WoodinGHLarsonCHSandwich
import UltimateL_WoodinGHLarsonArithmeticCone
import UltimateL_WoodinGHLarsonNativeGeneratorImage

/-! Identifying the small collapse with the genuine higher S-degree
real model, then using CH there to bound the ground powerset. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative YesMetaZFC.SetTheory.Internal Descriptive
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M N P : Structure.{0}}

theorem gh_larson_filter_from_graph_in_submodel
    (Z : M.Models ZF) (V : P.Models ZF) (e : FullMap N M) (j : FullMap P M)
    (k : FullMap N P) (agree : ∀ a, j.map (k.map a) = e.map a)
    {B : N.Domain} {H : M.Domain} {F₀ : P.Domain} (small : M.MemberSubset H (e.map B))
    (readAll : ∀ p, M.mem (e.map p) H ↔ N.mem p B ∧ M.MemberSubset (e.map p) (j.map F₀)) :
    ∃ H₀, j.map H₀ = H := by
  let B₀ := k.map B
  obtainₛ H₀,read := ⟪p ∈ B₀ | p ⊆ F₀⟫ via₀ (ZF.modelsKP V)
  have good p : M.mem (e.map p) (j.map H₀) ↔ M.mem (e.map p) H := by
    rw [← agree p]
    refine (image_member_l j.map j.inj j.full).trans ((read (k.map p)).trans ?_)
    rw [agree p]
    refine ⟨?_,?_⟩
    · rintro ⟨pb,sub⟩
      exact (readAll p).mpr ⟨k.mem.mp pb,(agree p) ▸ (image_subset_iff_l j.map j.inj j.full).mpr sub⟩
    · intro h
      obtain ⟨pb,sub⟩ := (readAll p).mp h
      exact ⟨k.mem.mpr pb,(image_subset_iff_l j.map j.inj j.full).mp ((agree p).symm ▸ sub)⟩
  have Hsub : M.MemberSubset (j.map H₀) (e.map B) := by
    rw [← agree B]
    exact (image_subset_iff_l j.map j.inj j.full).mpr (fun p hp => ((read p).mp hp).1)
  refine ⟨H₀,Z.1.eq_of_same_members _ _ (fun p => ⟨?_,?_⟩)⟩
  · intro h
    obtain ⟨q,_,rfl⟩ := (e.full B p).mp (Hsub p h)
    exact (good q).mp h
  · intro h
    obtain ⟨q,_,rfl⟩ := (e.full B p).mp (small p h)
    exact (good q).mpr h

theorem gh_larson_succ_hartogs (Z : N.Models ZF) {a b : N.Domain}
    (h : N.IsCardinalSuccessor (kp_pair_l (ZF.modelsKP Z)) b a) :
    N.IsHartogsNumber (kp_pair_l (ZF.modelsKP Z)) b a :=
  ⟨h.1.1,fun _ o => ⟨ZF.cardinal_succ_bound_l _ Z h,ZF.cardinal_succ_mem_l _ Z h o⟩⟩

theorem gh_larson_ch_value_to_ch (Z : N.Models ZF) {w κ : N.Domain}
    (h : GhLarsonCHValue Z w κ) : CH_d (kp_pair_l (ZF.modelsKP Z)) := by
  let I := kp_pair_l (ZF.modelsKP Z)
  obtain ⟨R,r,κc,small⟩ := h
  obtainₛ A,ap := ⟪𝒫(w)⟫
  obtain ⟨f,ff⟩ := gh_larson_subsets_of_omega_into_reals Z r (fun p hp => (ap p).mp hp)
  obtain ⟨g,gg⟩ := small
  exact ⟨w,A,κ,r.1,ap,gh_larson_succ_hartogs Z κc,ZF.exists_compositionInjection Z I ff gg⟩

set_option maxHeartbeats 2000000 in
theorem gh_larson_gch_of_upper_ch (Z : M.Models ZF)
    {w S R x A ξ : M.Domain}
    (real : Baire_d (kp_pair_l (ZF.modelsKP Z)) w R)
    (ad : AD_d (kp_pair_l (ZF.modelsKP Z))) (dc : Dc_d (kp_pair_l (ZF.modelsKP Z)) w)
    (oξ : M.IsOrdinal ξ) (sξ : M.MemberSubset S ξ)
    (seed : Seed (M:=M) S x A) (xr : M.mem x R)
    (up : ∀ y B (q : Seed (M:=M) S y B), M.mem y R → GhSIn S y x →
      GhLarsonFibreCH Z w B q.transitive) :
    GhLarsonFibreGCH Z w A seed.transitive := by
  let N := relativeModel Z A
  let Z₀ : N.Models ZF := la_model_zf_l A Z seed.transitive
  let K₀ := ZF.modelsKP Z₀
  let I₀ := kp_pair_l K₀
  let e : FullMap N M := ⟨Subtype.val,(la_inner_l Z seed.transitive).inj,(la_inner_l Z seed.transitive).full⟩
  let w₀ : N.Domain := ⟨w,la_ordinal_l A (ZF.models_kpi_l Z) seed.transitive (real.1.isOrdinal (ZF.modelsKP Z))⟩
  have hw₀ := la_omega_l A Z seed.transitive real.1
  have xf : Fn0_d w w x := fn0_of_function_l (ZF.modelsKP Z) ((real.2 x).mp xr)
  have C : N.Models ZFC := gh_larson_local_model_zfc Z real.1 oξ sξ xf seed
  obtain ⟨R₀,real₀⟩ := baire_exists_l I₀ Z₀ hw₀
  have fibre : M.MemberSubset (e.map R₀) R := by
    intro a ha
    obtain ⟨b,br,rfl⟩ := (e.full R₀ a).mp ha
    exact (real.2 _).mpr (image_function_l
      (hEN:=Z.1) (hPN:=KP.exists_pair (ZF.modelsKP Z)) e.map e.inj e.full ((real₀.2 b).mp br))
  obtain ⟨κ,κs,_⟩ := ZF.cardinalSuccessor_existsUnique Z₀ I₀ (hw₀.isOrdinal K₀)
  obtain ⟨δ,δs,_⟩ := ZF.cardinalSuccessor_existsUnique Z₀ I₀ κs.1.1
  obtain ⟨η,ηs,_⟩ := ZF.cardinalSuccessor_existsUnique Z₀ I₀ δs.1.1
  have κh := gh_larson_succ_hartogs Z₀ κs
  have δh := gh_larson_succ_hartogs Z₀ δs
  have ηh := gh_larson_succ_hartogs Z₀ ηs
  obtainₛ X,Xpow := ⟪𝒫(κ)⟫ via Z₀
  obtain ⟨B,L,H,O,g,b,i,j,F,U,size,small,bg,ic,jH,align,ff,onto,first,read,val⟩ :=
    gh_larson_small_collapse_actual_extension C Z e real ad dc real₀ fibre κh δh
  let G := fun p => M.mem (e.map p) H
  let E := extension_l N (ZFC.models_zf_l C) B L B G
  let ZE : E.Models ZF := preserves_zf_l O (ZFC.models_zf_l C) g
  let IE := kp_pair_l (ZF.modelsKP ZE)
  have hwe := image_omega_kp_l i.map i.inj i.full Z₀ (ZF.modelsKP ZE) hw₀
  obtain ⟨RE,realE⟩ := baire_exists_l IE ZE hwe
  obtain ⟨Q,T,one,zero,qp,ti,ow,zw,ne⟩ := gh_larson_collapse_ground_arithmetic Z₀ hw₀
  obtain ⟨qp',ti'⟩ := gh_larson_small_collapse_chart_image Z₀ ZE i qp ti
  obtain ⟨r,rR,code⟩ := gh_larson_encode_small_collapse_real ZE realE qp' ti' ff
    (i.mem.mpr ow) (i.mem.mpr zw) (fun eq => ne (i.inj eq))
  have rfn : Fn0_d w w (j.map r) := by
    have ft := image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair (ZF.modelsKP Z))
      j.map j.inj j.full ((realE.2 r).mp rR)
    have ft' := fn0_of_function_l (ZF.modelsKP Z) ft
    change Fn0_d (j.map (i.map w₀)) (j.map (i.map w₀)) (j.map r) at ft'
    have aw : j.map (i.map w₀) = w := align w₀
    simpa only [aw] using ft'
  obtain ⟨sa,xa⟩ := gh_s_seed_names Z seed
  let s₀ : N.Domain := ⟨S,sa⟩
  let x₀ : N.Domain := ⟨x,xa⟩
  have hasS : ∃ a, j.map a = S := ⟨i.map s₀,align s₀⟩
  have ord a (ao : M.IsOrdinal a) : ∃ d, j.map d = a := by
    let a₀ : N.Domain := ⟨a,la_ordinal_l A (ZF.models_kpi_l Z) seed.transitive ao⟩
    exact ⟨i.map a₀,align a₀⟩
  have xfn : Fn0_d w w (j.map (i.map x₀)) := by simpa only [align] using xf
  obtain ⟨z,zfn,zx,zr⟩ := gh_larson_join_baire_reals_in_full_class Z ZE j ord hasS real.1 xfn rfn
  rw [align x₀] at zx
  obtain ⟨A',q⟩ := seed_exists Z S (j.map z)
  let N' := relativeModel Z A'
  let Z' := la_model_zf_l A' Z q.transitive
  let k : FullMap N' M := ⟨Subtype.val,(la_inner_l Z q.transitive).inj,(la_inner_l Z q.transitive).full⟩
  have kord a (ao : M.IsOrdinal a) : ∃ d, k.map d = a :=
    ⟨⟨a,la_ordinal_l A' (ZF.models_kpi_l Z) q.transitive ao⟩,rfl⟩
  obtain ⟨l,agree⟩ := gh_larson_constructible_seed_into_class Z Z' k kord seed
    ⟨⟨S,(gh_s_seed_names Z q).1⟩,rfl⟩ ⟨⟨x,(gh_s_in_iff Z q).mp zx⟩,rfl⟩
  let rr : N'.Domain := ⟨j.map r,(gh_s_in_iff Z q).mp zr⟩
  have heκ : E.IsOrdinal (i.map κ) := image_ordinal_l i.map i.inj i.full Z₀.1
    (fun _ h => KP.mem_minimal_exists_d (ZF.modelsKP ZE) h) κh.1
  have same a : j.map (i.map a) = k.map (l.map a) := (align a).trans (agree a).symm
  obtain ⟨α,F₀,_,_,_,eq⟩ := gh_larson_small_collapse_decode_in_common_model Z' ZE Z k j
    (w:=l.map w₀) (P:=l.map Q) (C:=l.map T) (one:=l.map one) (r:=rr)
    (image_omega_kp_l l.map l.inj l.full Z₀ (ZF.modelsKP Z') hw₀)
    heκ (same w₀) (same Q) (same T) (same one) rfl ff onto code
  have readH p : M.mem (e.map p) H ↔ N.mem p B ∧ M.MemberSubset (e.map p) (k.map F₀) := by
    refine (read p).trans (and_congr_right fun _ => ?_)
    rw [eq,← align p]
    exact (image_subset_iff_l j.map j.inj j.full).symm
  obtain ⟨H₀,hH⟩ := gh_larson_filter_from_graph_in_submodel Z Z' e k l agree small readH
  obtain ⟨u,uj⟩ := gh_larson_factor_realized_extension Z (ZFC.models_zf_l C) Z' e k l agree j val ⟨H₀,hH⟩
  obtain ⟨v,vj⟩ := gh_larson_constructible_seed_into_class Z ZE j ord q hasS ⟨z,rfl⟩
  have zrR := (real.2 _).mpr (fn0_function_l (ZF.modelsKP Z) zfn)
  obtain ⟨h,ζ,ch⟩ := up (j.map z) A' q zrR zx
  have chE := gh_larson_ch_of_dual_factors Z' ZE k j v u vj uj (gh_larson_ch_value_to_ch Z' ch)
  have coding := gh_larson_collapse_ground_power_into_reals ZE i Xpow realE ff onto
  have wκ := (κh.2 w₀ (hw₀.isOrdinal K₀)).mpr
    (ZF.exists_inclusionInjection Z₀ I₀ (fun _ h => h))
  have κδ := (δh.2 κ κh.1).mpr (ZF.exists_inclusionInjection Z₀ I₀ (fun _ h => h))
  have wδ := δh.1.transitive κ κδ w₀ wκ
  have leδ := ZF.exists_inclusionInjection Z₀ I₀ (δh.1.transitive.memberSubset wδ)
  have sizeδ : N.CardinalLessOrEqual I₀ B δ := by
    obtain ⟨c,cc⟩ := size
    obtain ⟨d,dd⟩ := ZF.exists_inclusionInjection Z₀ I₀ (δh.1.transitive.memberSubset κδ)
    exact ZF.exists_compositionInjection Z₀ I₀ cc dd
  have bound := gh_larson_small_collapse_ground_bound_ch O C g hw₀
    ⟨δh.isCardinal Z₀ I₀,leδ⟩ δh ηh sizeδ bg i ic realE first chE coding
  exact ⟨w₀.property,κ,δ,X,κs,δs,Xpow,bound⟩

#print axioms gh_larson_filter_from_graph_in_submodel
#print axioms gh_larson_ch_value_to_ch
#print axioms gh_larson_gch_of_upper_ch
end UltimateL.Intro.RankMarker
