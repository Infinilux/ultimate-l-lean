import UltimateL_WoodinADTransfer
import UltimateL_Intro_AlternativeMap

/-! Pointwise capture at a reflecting height of L(A,ℝ). Neither OD of A
nor UB of A in the inner rank segment is assumed. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing LargeCardinal Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

include Z in
theorem od_ja_of_ad {w R A S Y : M.Domain} (real : Baire_d I w R)
    (ad : AD_d I) (sub : M.MemberSubset A R) (seed : Seed (M := M) A R S)
    (d : RankCut Z) (k : (d.model Z).Models ZF)
    (level : Ja_d (M := M) S d.α Y) : Od_d (M := M) Y := by
  obtain ⟨v, hv⟩ := ZF.exists_omega k
  obtain ⟨r, hr⟩ := baire_exists_l (kp_pair_l (ZF.modelsKP k)) k hv
  have up := cut_baire_up Z d k hr
  obtain rfl := up.1.eq_l Z.1 real.1
  obtain rfl := baire_unique_l I Z.1 up real
  obtain ⟨a, s, rfl, rfl, t⟩ := seed_at_cut Z d k (r := r) sub seed
  exact od_ja_at_ad_cut Z d k hr (ad_to_cut Z d k ad) (fun x hx => sub x.val hx) t level

variable {w R A S : M.Domain} (seed : Seed (M := M) A R S)
local_alias "L" => relativeModel Z S
local_alias "W" => la_model_zf_l S Z seed.transitive
local_alias "J" => kp_pair_l (ZF.modelsKP W)

/-- The level is computed in the outer model. Its OD proof is obtained
inside L(A,ℝ), where the two ordinal parameters are available. -/
theorem relative_layer_od_of_ad (real : Baire_d I w R) (sub : M.MemberSubset A R)
    (ad : AD_d J) (d : RankCut W) (k : (d.model W).Models ZF)
    {Y : M.Domain} (level : Ja_d (M := M) S d.α.val Y) :
    Od_d (M := L) ⟨Y, la_layer_l S (ZF.models_kpi_l Z) level⟩ := by
  have e := la_inner_l Z seed.transitive
  let b : L.Domain := ⟨A, seed.contains_left Z⟩
  obtain ⟨v, real'⟩ := Wadge.reflect_reals Z W e (r := seed.real Z) real
  obtain ⟨t, ht⟩ := seed_exists W b (seed.real Z)
  have eq : t.val = S := (ht.image Z W e).unique Z seed
  obtain ⟨y, hy⟩ := ja_value_exists_l t (ZF.models_kpi_l W) d.α
  have up := ja_value_image_l Subtype.val e.inj e.full hy
  rw [eq] at up
  have ey : y = (⟨Y, la_layer_l S (ZF.models_kpi_l Z) level⟩ : L.Domain) :=
    Subtype.ext (ja_value_unique_l S (ZF.models_kpi_l Z) up level.2)
  rw [← ey]
  exact od_ja_of_ad W (A := b) real' ad (fun x hx => sub x.val hx) ht d k ⟨v_ordinal_l J d.rank, hy⟩

/-- A real defined over this layer is captured by the original UB parameter. -/
theorem capture_at_ad_height {x Γ Y : M.Domain} (real : Baire_d I w R)
    (good : TopGamma (M := M) w R Γ) (ha : M.mem A Γ) (hx : M.mem x R)
    (ad : AD_d J) (d : RankCut W) (k : (d.model W).Models ZF)
    (level : Ja_d (M := M) S d.α.val Y) (law : DefinedOn (M := M) Y x) :
    RealCapture Z R Γ x :=
  level_capture Z real hx ha seed level law
    (relative_layer_od_of_ad Z seed real ((good A).mp ha).1 ad d k level)

#print axioms od_ja_of_ad
#print axioms relative_layer_od_of_ad
#print axioms capture_at_ad_height
end UltimateL.Intro.RankMarker
