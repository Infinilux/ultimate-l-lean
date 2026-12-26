import UltimateL_WoodinGHWoodinProductReal
import YesMetaZFC.Model.Forcing.Ground.TreeShift

/-! # The ambient natural numbers and the same finite-word space

Every HOD row and the full native product uses the actual ω. The full
space of finite natural sequences is present on every row and its native
product value is exactly the original finite-word space, including for
nonstandard object models. -/
namespace UltimateL.Intro.RankMarker.WoodinProduct.Hod
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal FilterZF
open UltimateL.Sealing
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {I U F P w S : M.Domain}
variable (hw : M.IsOmega w) (dc : Dc_d J w) (params : Fn0_d I P F) (u : Maximal_d (ℳ:=M) I U) (cc : Cc_d w I U)
local_alias "H" => model Z u.1 F
local_alias "e" => fullMap Z hw dc params u cc
local_alias "W" => ZFC.models_zf_l (model_zfc Z params u)

noncomputable def rowMap (p : M.Domain) : FullMap (hb_model_l Z p) M where
  map := Subtype.val
  inj := fun _ _ h => Subtype.ext h
  full := fun a y => ⟨fun h => ⟨⟨y,ha_trans_l a.property h⟩,h,rfl⟩,fun ⟨_,h,eq⟩ => eq ▸ h⟩

include hw in
theorem row_omega (a : Section I F) (r : ∀ i : Index I, val a i = w) (i : Index I) :
    (hb_model_l Z (param params i)).IsOmega (atRow Z params i a) := by
  let j := rowMap Z (param params i)
  let V := hb_model_zf_l Z (param params i)
  obtain ⟨v,iv⟩ := ZF.exists_omega V
  have eq : j.map v=w := (image_omega_kp_l j.map j.inj j.full V K iv).eq_l Z.1 hw
  have k : v = atRow Z params i a := Subtype.ext (eq.trans (r i).symm)
  exact k ▸ iv

include hw params in
theorem native_omega (a : Section I F) (r : ∀ i : Index I, val a i = w) : H.IsOmega (germ u.1 a) := by
  let as : Fin 1 → Section I F := fun _ => a
  let φ : Formula 1 1 := Formula.isOmega .newest
  apply (Formula.satisfies_isOmega_iff (productEnv Z u.1 as a) .newest).mp
  exact (los Z params u φ (Formula.isOmega_freeClosed .newest rfl) as a).mpr
    ⟨I,u.1.2.1,fun i _ => (Formula.satisfies_isOmega_iff (localEnv Z params i as a) .newest).mpr (row_omega Z hw params a r i)⟩

include Z in
include hw in
theorem row_space (space : Fseq_space_d J w w S) (p : M.Domain) :
    ∃ s : (hb_model_l Z p).Domain, s.val=S := by
  let j := rowMap Z p
  let V := hb_model_zf_l Z p
  obtain ⟨v,iv⟩ := ZF.exists_omega V
  have isw := image_omega_kp_l j.map j.inj j.full V K iv
  have eqw := isw.eq_l Z.1 hw
  obtain ⟨s,isS⟩ := ZF.fseq_space_exists_l (kp_pair_l (ZF.modelsKP V)) V iv v
  have abs := image_fseq_l V Z j.map j.inj j.full iv isw isS
  rw [eqw] at abs
  exact ⟨s,Z.1.eq_of_same_members _ _ fun t => (abs t).trans (space t).symm⟩

include hw in
theorem row_words (space : Fseq_space_d J w w S) (a b : Section I F)
    (r : ∀ i : Index I, val a i = w) (s : ∀ i : Index I, val b i = S) (i : Index I) :
    Fseq_space_d (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z (param params i))))
      (atRow Z params i a) (atRow Z params i a) (atRow Z params i b) := by
  let j := rowMap Z (param params i)
  let V := hb_model_zf_l Z (param params i)
  let v := atRow Z params i a
  have vw := row_omega Z hw params a r i
  obtain ⟨s',ss⟩ := ZF.fseq_space_exists_l (kp_pair_l (ZF.modelsKP V)) V vw v
  have abs := image_fseq_l V Z j.map j.inj j.full vw (image_omega_kp_l j.map j.inj j.full V K vw) ss
  have eq : j.map v=w := r i
  rw [eq] at abs
  have id : s' = atRow Z params i b := Subtype.ext ((Z.1.eq_of_same_members _ _ fun t => (abs t).trans (space t).symm).trans (s i).symm)
  exact id ▸ ss

theorem rigid_words (space : Fseq_space_d J w w S) (a b : Section I F)
    (r : ∀ i : Index I, val a i = w) (s : ∀ i : Index I, val b i = S) :
    Fseq_space_d (kp_pair_l (ZF.modelsKP W)) (germ u.1 a) (germ u.1 a) (germ u.1 b) ∧ e.map (germ u.1 b)=S := by
  let t : Fin 2 → Section I F := fun j => [a,b].get j
  let φ : Formula 1 2 := fseq_space_m (𝒞:=kpair_convention_l) (.bound 0) (.bound 0) (.bound 1)
  let Y := kp_pair_l (ZF.modelsKP W)
  have s' := (fseq_space_sat_l Y W.1 (productEnv Z u.1 t b) (.bound 0) (.bound 0) (.bound 1)).mp
    ((los Z params u φ (fseq_space_m_freeClosed _ _ _ rfl rfl rfl) t b).mpr
      ⟨I,u.1.2.1,fun i _ => (fseq_space_sat_l (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z (param params i))))
        (hb_model_zf_l Z (param params i)).1 (localEnv Z params i t b) (.bound 0) (.bound 0) (.bound 1)).mpr
        (row_words Z hw params space a b r s i)⟩)
  have ww := native_omega Z hw params u a r
  have v := image_omega_kp_l e.map e.inj e.full W K ww
  have abs := image_fseq_l W Z e.map e.inj e.full ww v s'
  have eq := v.eq_l Z.1 hw
  change Fseq_space_d J (e.map (germ u.1 a)) (e.map (germ u.1 a)) (e.map (germ u.1 b)) at abs
  rw [eq] at abs
  exact ⟨s',Z.1.eq_of_same_members _ _ fun t => (abs t).trans (space t).symm⟩

#print axioms native_omega
#print axioms rigid_words
end UltimateL.Intro.RankMarker.WoodinProduct.Hod
