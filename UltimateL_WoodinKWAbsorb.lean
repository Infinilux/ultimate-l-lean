import UltimateL_WoodinKWPowerStep
import UltimateL_WoodinGHWoodinAbsorptionChecked

/-! Absorb a *given* small generic by a single collapse inside the actual
exterior. The second generic exists by the small-powers theorem there.
The final full map fixes all ground values and its range contains the
given filter itself, not a copy over some other ground. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open UltimateL.Intro UltimateL.Sealing YesMetaZFC.Model.Forcing.Internal
open Internal FilterZF
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 900000
open LargeCardinal Pmax

variable {N : Structure.{0}} (C : N.Models ZFC)
local_alias "W" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP W)
variable (e : FullMap N M) {w Ω : M.Domain} (small : GhKWSmallPowers Z w Ω)
theorem gh_kw_iso_full {A B : Structure.{0}} {i : A.Domain → B.Domain}
    (mem : ∀ a b, A.mem a b ↔ B.mem (i a) (i b)) (onto : Function.Surjective i) :
    ∀ a y, B.mem y (i a) ↔ ∃ x, A.mem x a ∧ i x = y := by
  intro a y
  obtain ⟨x,rfl⟩ := onto y
  exact ⟨fun h => ⟨x,(mem x a).mpr h,rfl⟩,by rintro ⟨z,h,eq⟩; exact eq ▸ (mem z a).mp h⟩

include small C

theorem gh_kw_absorb {Q T b v κ D O : N.Domain} {F : M.Domain}
    (ord : Cond_order_d N Q T Q) (sub : M.MemberSubset F (e.map Q))
    (g : Generic_d N Q T Q (fun q => M.mem (e.map q) F))
    (bg : M.mem (e.map b) F) (top : ∀ q,N.mem q Q → Entry_d N q b T)
    (hw : N.IsOmega v) (card : N.IsUncountableCardinal I v κ)
    (size : N.CardinalLessOrEqual I Q κ) (lt : M.mem (e.map κ) Ω)
    (sp : Fseq_space_d I v κ D) (L : Cond_order_d N D O D)
    (read : ∀ q r, Entry_d N q r O ↔ N.mem q D ∧ N.mem r D ∧ N.MemberSubset r q) :
    ∃ G, Generic_d N D O D G ∧
      ∃ k : FullMap (extension_l N W D O D G) M,
        (∀ a y, Gval_d N D O D G a y → k.map y = e.map a) ∧ ∃ t, k.map t = F := by
  let H := fun q => M.mem (e.map q) F
  let E := extension_l N W Q T Q H
  let CE := preserves_zfc_l ord C g
  let Z₁ := preserves_zf_l ord W g
  obtain ⟨j,cj,fj,ij⟩ := check_map_l ord W g bg
  obtain ⟨l,t,ft,fix,_⟩ := gh_larson_fibre_extension_grounded Z W e ord sub g
  have own a := (gval_check_map_l ord W g bg j cj a (j a)).mpr rfl
  have old a : l.map (j a) = e.map a := fix a (j a) (own a)
  have newω := image_omega_kp_l j ij fj W (ZF.modelsKP Z₁) hw
  have newSp := image_fseq_l W Z₁ j ij fj hw newω sp
  have newL := image_cond_order_l (ZF.modelsKP W) Z₁.1 j ij fj L
  obtain ⟨K₀,subK,gK⟩ := gh_kw_full_collapse Z CE l small newω
    (show M.mem (l.map (j κ)) Ω by rw [old]; exact lt) newSp newL
  obtain ⟨u,_,_,fix₂,_⟩ := gh_larson_fibre_extension_grounded Z Z₁ l newL subK gK
  obtain ⟨G,gg,φ,mem,inj,onto,over⟩ := fseq_pair_absorption_l C ord L hw card size sp read
    top g bg j cj (fun _ _ _ _ => Iff.rfl) newL gK
  let A := extension_l N W D O D G
  let B := extension_l E Z₁ (j D) (j O) (j D) (fun q => M.mem (l.map q) K₀)
  let i : FullMap A B := ⟨φ,inj,gh_kw_iso_full mem onto⟩
  refine ⟨G,gg,FullMap.composed i u,fun a y hy =>
    (fix₂ (j a) (φ y) ((over a y).mp hy)).trans (old a),?_⟩
  obtain ⟨q,qg⟩ := gK.inhabited
  obtain ⟨k,ck,_,_⟩ := check_map_l newL Z₁ gK qg
  obtain ⟨z,hz⟩ := onto (k t)
  refine ⟨z,(congrArg u.map hz).trans ?_⟩
  exact (fix₂ t (k t) ((gval_check_map_l newL Z₁ gK qg k ck t (k t)).mpr rfl)).trans ft

#print axioms gh_kw_absorb
end UltimateL.Intro.RankMarker
