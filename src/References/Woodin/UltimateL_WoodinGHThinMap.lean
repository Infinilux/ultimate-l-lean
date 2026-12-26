import UltimateL_WoodinDerivedHCSameReals
import UltimateL_WoodinGHThinHod

/-! Elementary comparison for HC with the empty predicate. Maps
covering the same reals are onto on HC. The HOD inclusion, in contrast,
uses the projective section argument. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax
local_alias "H" => hod_model_l Z
local_alias "W" => ZFC.models_zf_l (hod_zfc Z)
local_alias "I" => kp_pair_l (ZF.modelsKP W)

variable {N O : Structure.{0}} {w : M.Domain}

def GhThinMap (j : FullMap M N) (w : M.Domain) : Prop :=
  ∀ e, (∀ a, ¬ M.mem a e) → ∀ {n} (φ : Kh_form_m n) (v : Fin n → M.Domain),
    (∀ i, Kh_counted_d w (v i)) →
      (Kh_truth_d e (Kh_counted_d w) φ v ↔
        Kh_truth_d (j.map e) (Kh_counted_d (j.map w)) φ (j.map ∘ v))

theorem gh_thin_empty (j : FullMap M N) {e : M.Domain} (empty : ∀ a, ¬ M.mem a e) :
    ∀ b, ¬ N.mem b (j.map e) := fun b h =>
  ((j.full e b).mp h).elim fun a ha => empty a ha.1

include Z in
theorem gh_thin_counted (Y : N.Models ZF) (j : FullMap M N)
    {x : M.Domain} (xh : Kh_counted_d w x) : Kh_counted_d (j.map w) (j.map x) := by
  obtain ⟨T,h,c⟩ := xh
  let ρ : Env M 4 := ⟨fun i => [w,T,h,x].get i,fun _ => w⟩
  refine ⟨j.map T,j.map h,?_⟩
  exact (kc_cover_sat_l Y.1 (image_env_l j.map ρ) (.bound 0) (.bound 1) (.bound 2) (.bound 3)).mp
    ((delta0_image_l j.map j.inj j.full (kc_cover_delta_l ..) ρ).mp
      ((kc_cover_sat_l Z.1 ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3)).mpr c))

include Z in
theorem gh_thin_compose (Y : N.Models ZF) (j : FullMap M N) (k : FullMap N O)
    (low : GhThinMap j w) (high : GhThinMap k (j.map w)) :
    GhThinMap (j.composed k) w := by
  intro e empty n φ v hv
  exact (low e empty φ v hv).trans
    (high _ (gh_thin_empty j empty) φ _ (fun i => gh_thin_counted Z Y j (hv i)))

theorem gh_thin_hod {u : H.Domain} {R : M.Domain} (hw : H.IsOmega u)
    (real : Baire_d J u.val R) (ad : AD_d J) (dc : Dc_d J u.val) :
    GhThinMap (ghHodIncl Z) u := by
  intro e empty n φ v hv
  exact gh_hod_empty_hc Z hw real ad dc empty φ v hv

theorem gh_thin_same_reals (Y : N.Models ZF) (j : FullMap M N)
    {R : M.Domain} (real : Baire_d J w R)
    (upper : Baire_d (kp_pair_l (ZF.modelsKP Y)) (j.map w) (j.map R)) (dc : Dc_d J w) :
    GhThinMap j w := by
  intro e _ n φ v hv
  clear hv
  have same := hc_image_of_full_real_set j Z Y real upper dc
  induction φ with
  | falsum => rfl
  | equal i k => exact j.inj.eq_iff.symm
  | member i k => exact j.mem.symm
  | holds i => exact j.mem.symm
  | neg φ ih => exact not_congr (ih v)
  | conj φ ψ ih kh => exact and_congr (ih v) (kh v)
  | existsE φ ih =>
    have push (x : M.Domain) :
        j.map ∘ Fin.cases x v = Fin.cases (j.map x) (j.map ∘ v) :=
      funext (Fin.cases rfl (fun _ => rfl))
    constructor
    · rintro ⟨x,xh,ok⟩
      exact ⟨j.map x,(same _).mpr ⟨x,xh,rfl⟩,push x ▸ (ih _).mp ok⟩
    rintro ⟨x,xh,ok⟩
    obtain ⟨y,yh,rfl⟩ := (same _).mp xh
    exact ⟨y,yh,(ih _).mpr ((push y).symm ▸ ok)⟩

#print axioms gh_thin_empty
#print axioms gh_thin_counted
#print axioms gh_thin_compose
#print axioms gh_thin_hod
#print axioms gh_thin_same_reals
end UltimateL.Intro.RankMarker
