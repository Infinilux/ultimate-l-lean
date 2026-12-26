import UltimateL_WoodinPartialLevel

/-! Defining a relative Jensen layer by the index and an ordinal code.
The index is moved through both inclusions, not assumed to be in the cut. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing LargeCardinal Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

noncomputable def decodedJaSchema : UnarySchema 2 :=
  ⟨closedₛ[show Definitional.Formula.FreeClosed
    (Definitional.Formula.existsE (.conj
      (od_eval_m (𝒞 := kpair_convention_l) (.bound 3) .newest)
      (Relative.ja_value_m .newest (.bound 2) (.bound 1))) : Formula 1 3) from
      ⟨od_eval_m_freeClosed _ _ rfl rfl, Relative.ja_value_m_freeClosed _ _ _ rfl rfl rfl⟩]
    .existsE (.conj (od_eval_m (𝒞 := kpair_convention_l) (.bound 3) .newest)
      (Relative.ja_value_m .newest (.bound 2) (.bound 1)))⟩

include Z in
theorem od_relative_ja {T β Y : M.Domain} (od : Od_d (M := M) T)
    (lev : Ja_d (M := M) T β Y) : Od_d (M := M) Y := by
  obtain ⟨p, hp⟩ := (od_code_range_l I Z).mp od
  let ρ : Env M 2 := ⟨fun i => [β,p].get i, fun _ => β⟩
  refine od_of_unique_l Z decodedJaSchema ρ
    (Fin.cases lev.1 (Fin.cases (od_eval_ordinal_l I Z hp) (fun i => i.elim0))) ?_
  intro y
  simp only [schema_read, decodedJaSchema, Formula.satisfies_exists_iff,
    Formula.satisfies_conj_iff, od_eval_sat_l I Z.1, Relative.ja_value_sat_l]
  constructor
  · rintro ⟨s, hs, jy⟩
    obtain rfl := od_eval_unique_l I Z hs hp
    exact ja_value_unique_l s (ZF.models_kpi_l Z) jy lev.2
  · rintro rfl
    exact ⟨T, hp, lev.2⟩

/-- Only the seed needs to be OD in its own relative model. The layer
and its index are reconstructed there by absoluteness and uniqueness. -/
theorem od_layer_in_relative {T β Y : M.Domain} (trans : M.TransitiveSet T)
    (od : Od_d (M := relativeModel Z T) ⟨T, la_seed_l T (ZF.models_kpi_l Z)⟩)
    (lev : Ja_d (M := M) T β Y) :
    Od_d (M := relativeModel Z T) ⟨Y, la_layer_l T (ZF.models_kpi_l Z) lev⟩ := by
  let L := relativeModel Z T
  let W := la_model_zf_l T Z trans
  let e := la_inner_l Z trans
  let s : L.Domain := ⟨T, la_seed_l T (ZF.models_kpi_l Z)⟩
  let b : L.Domain := ⟨β, la_ordinal_l T (ZF.models_kpi_l Z) trans lev.1⟩
  have ob : L.IsOrdinal b :=
    (KP.kp_ord_image_l (ZF.modelsKP W) (ZF.modelsKP Z) Subtype.val e.inj e.full).mpr lev.1
  obtain ⟨y, hy⟩ := ja_value_exists_l s (ZF.models_kpi_l W) b
  have up := ja_value_image_l Subtype.val e.inj e.full hy
  have eq : y = (⟨Y, la_layer_l T (ZF.models_kpi_l Z) lev⟩ : L.Domain) :=
    Subtype.ext (ja_value_unique_l T (ZF.models_kpi_l Z) up lev.2)
  rw [← eq]
  exact od_relative_ja W od ⟨ob, hy⟩

variable (d : RankCut Z)
local_alias "K" => d.model Z
variable (k : K.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP k)

/-- Capture for self-OD seeds, without any assumed formula for the
level or a surjection onto its ordinal. -/
theorem capture_partial_of_od_seed {w r g x b t : K.Domain} {β Y F : M.Domain}
    (real : Baire_d J w r) (hx : K.mem x r)
    (bg : K.mem b g) (seed : Seed (M := K) b r t)
    (od : Od_d (M := relativeModel k t) ⟨t, la_seed_l t (ZF.models_kpi_l k)⟩)
    (lev : Ja_d (M := M) t.val β Y) (code : PartialRealCode (M := M) r.val Y F)
    (law : DefinedOn (M := M) Y x.val) : RealCapture k r g x := by
  have tr : M.TransitiveSet t.val := by
    have full := rank_inclusion (v_transitive_l I d.rank) d.ne
    intro a ha c hc
    obtain ⟨u, hu, rfl⟩ := (full t a).mp ha
    obtain ⟨v, hv, rfl⟩ := (full u c).mp hc
    exact seed.transitive u hu v hv
  obtain ⟨θ, ht⟩ := theta_exists Z r.val
  have lt := partial_level_below_theta Z ht tr lev code
  have low := (v_ordinal_l I d.rank).transitive θ (theta_below_cut Z d k ht) β lt
  obtain ⟨a, y, _, _, h, defn⟩ := level_down Z d k low lev law
  exact level_capture k real hx bg seed h defn (od_layer_in_relative k seed.transitive od h)

#print axioms od_relative_ja
#print axioms od_layer_in_relative
#print axioms capture_partial_of_od_seed
end UltimateL.Intro.RankMarker
