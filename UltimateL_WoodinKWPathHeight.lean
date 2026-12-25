import UltimateL_WoodinKWPathHC
import UltimateL_WoodinGHLarsonOmegaTwoAtlas

/-! The candidate ordinals in the finite stages of Koellner–Woodin
§6 are honest ω₂'s in the indicated parameter-HODs.  They are
countable in the old AD model, not inside those HODs. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open UltimateL.Intro
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
open LargeCardinal Pmax Internal YesMetaZFC.Model.Forcing.Internal
set_option maxHeartbeats 2400000

theorem gh_kw_hc_ordinal {w α : M.Domain} (hw : M.IsOmega w) (oa : M.IsOrdinal α) :
    Kh_counted_d w α ↔ M.CardinalLessOrEqual J α w := by
  constructor
  · rintro ⟨T,h,cover⟩
    have fn := fn0_function_l K cover.2.2.1
    have inj : M.IsSetInjective J h := fun a c i ai ci =>
      cover.2.2.2 a (fn.input_mem_of_pairMember ai) c (fn.input_mem_of_pairMember ci) i
        (fn.output_mem_of_pairMember ai) ai ci
    obtain ⟨s,si⟩ := ZF.exists_inclusionInjection Z J (cover.1 α cover.2.1)
    exact ZF.exists_compositionInjection Z J si (show M.IsSetInjectionFromTo J h T w from ⟨fn,inj⟩)
  · intro cnt
    obtainₛ T,ins := ⟪α ∪ {α}⟫
    obtain ⟨h,fn,inj⟩ := ZF.countable_insert_l J Z hw cnt ins
    refine ⟨T,h,?_,(ins α).mpr (.inr rfl),fn0_of_function_l K fn,
      fun a _ b _ y _ => inj a b y⟩
    intro a ha b hb
    rcases (ins a).mp ha with h | rfl
    · exact (ins b).mpr (.inl (oa.transitive a h b hb))
    · exact (ins b).mpr (.inl hb)

def GhKWOmegaTwo (q δ : M.Domain) : Prop :=
  let H := hb_model_l Z q
  ∃ v d : H.Domain, H.IsOmega v ∧
    GhLarsonOmegaTwoValue (hb_model_zf_l Z q) v d ∧ d.val=δ

theorem gh_kw_height_total (q : M.Domain) : ∃ δ, GhKWOmegaTwo Z q δ ∧
    ∀ s, GhKWOmegaTwo Z q s → s=δ := by
  let W := hb_model_zf_l Z q
  obtain ⟨v,vo⟩ := ZF.exists_omega W
  obtain ⟨d,h,only⟩ := gh_larson_omega_two_value_exists_unique W (vo.isOrdinal (ZF.modelsKP W))
  refine ⟨d.val,⟨v,d,vo,h,rfl⟩,?_⟩
  rintro _ ⟨u,s,uo,h',rfl⟩
  have eq := uo.eq_l W.1 vo
  rw [eq] at h'
  exact congrArg Subtype.val (only s h')

theorem gh_kw_height_upper {w R Ω q δ : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (one : M.IsHartogsNumber J Ω w) (h : GhKWOmegaTwo Z q δ) : M.mem δ Ω := by
  let W := hb_model_zf_l Z q
  let e := ghKWHODMap Z q
  obtain ⟨v,d,vo,⟨κ,kc,dd⟩,rfl⟩ := h
  obtain ⟨r,b⟩ := baire_exists_l (kp_pair_l (ZF.modelsKP W)) W vo
  have eq := (image_omega_kp_l e.map e.inj e.full W K vo).eq_l Z.1 real.1
  have real' : Baire_d J (e.map v) R := eq.symm ▸ real
  have fibre := gh_larson_baire_full_subset Z W e b real'
  have hj := gh_larson_hartogs_of_cardinal_successor W (vo.isOrdinal (ZF.modelsKP W)) kc
  exact (one.2 _ ((KP.kp_ord_image_l (ZF.modelsKP W) K e.map e.inj e.full).mp dd.1.1)).mpr
    (gh_larson_inner_omega_two_countable Z W e (hb_model_zfc_l Z q) real ad dc b fibre hj dd)

theorem gh_kw_height_lower {α q δ : M.Domain}
    (ao : M.IsOrdinal α) (h : GhKWOmegaTwo Z q δ)
    (hc : let L := hb_model_l Z q
          ∃ v a : L.Domain, L.IsOmega v ∧ Kh_counted_d v a ∧ a.val = α) : M.mem α δ := by
  let W := hb_model_zf_l Z q
  let e := ghKWHODMap Z q
  obtain ⟨v,d,vo,⟨κ,kc,dd⟩,rfl⟩ := h
  obtain ⟨u,a,uo,small,rfl⟩ := hc
  have eq := uo.eq_l W.1 vo
  rw [eq] at small
  have aord : (hb_model_l Z q).IsOrdinal a := (KP.kp_ord_image_l (ZF.modelsKP W) K e.map e.inj e.full).mpr ao
  have hj := gh_larson_hartogs_of_cardinal_successor W (vo.isOrdinal (ZF.modelsKP W)) kc
  exact dd.1.1.transitive _ dd.2.1 _ ((hj.2 _ aord).mpr ((gh_kw_hc_ordinal W vo aord).mp small))

#print axioms gh_kw_hc_ordinal
#print axioms gh_kw_height_total
#print axioms gh_kw_height_upper
#print axioms gh_kw_height_lower
end UltimateL.Intro.RankMarker
