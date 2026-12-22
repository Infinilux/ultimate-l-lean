import UltimateL_WoodinPrefixNames
import UltimateL_WoodinWilsonLiftedCover
import UltimateL_WoodinWilsonRealizedProbe
import YesMetaZFC.Model.Forcing.Proper.Hereditary.Cardinal

/-! # Old signed sections in the raised actual collapse stage

The source pair only has to cover the bounded tail to the raised ordinary
stage, not a further, possibly larger common probe. A factor comparison
that initially names only ground checks can read the very same underlying
lower-stage names for both trees, even if they were not ground objects. -/

namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive Stationary LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.CaptureModel

universe u v w g

section Raised
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
variable {P₀ R₀ P R F₀ : M.Domain}
    (lo : Cond_order_d M P₀ R₀ P₀) (hi : Cond_order_d M P R P)
    {G : M.Domain → Prop} (gen : Generic_d M P R P G)
local_alias "H" => fun p => M.mem p P₀ ∧ G p
local_alias "A" => extension_l M Z P₀ R₀ P₀ H
local_alias "B" => extension_l M Z P R P G
variable (small : Generic_d M P₀ R₀ P₀ H)
local_alias "ZA" => preserves_zf_l lo Z small
local_alias "ZB" => preserves_zf_l hi Z gen
local_alias "IB" => kp_pair_l (ZF.modelsKP ZB)
variable (j : FullMap M A) (ground : ∀ x, Gval_d M P₀ R₀ P₀ H x (j.map x))
variable {Q S : A.Domain} (tail : Cond_order_d A Q S Q) {K : A.Domain → Prop}
    (genericTail : Generic_d A Q S Q K)
local_alias "W" => extension_l A ZA Q S Q K
local_alias "ZW" => preserves_zf_l tail ZA genericTail

include ground tail genericTail in
/-- Force coverage for the lower-stage pair on the actual small tail,
then read its two signs in the raised stage via their exact name values.
The source pair need not cover another forcing above this stage. -/
theorem wilson_named_pair_on_raised_stage
    (reg : Reg_embed_d M P₀ R₀ P₀ P R P F₀)
    (edges : ∀ p q, Entry_d M p q F₀ ↔ M.mem p P₀ ∧ p = q)
    (iso : Miso_over_d B W (Gval_d M P R P G) (fun a => Gval_d A Q S Q K (j.map a)))
    {δ ω Rr X L Y F T S₀ : A.Domain}
    (pair : GroundPair ZA ω Rr X L Y F T S₀)
    (bound : WilsonCoverBelow (kp_pair_l (ZF.modelsKP ZA)) δ ω Y F T S₀)
    (sz : A.CardinalLess (kp_pair_l (ZF.modelsKP ZA)) Q δ) :
    ∃ i : FullMap A B,
      (∀ x τ, Qval_d M P₀ R₀ P₀ H τ x → Qval_d M P R P G τ (i.map x)) ∧
      Miso_over_d B W (fun x y => i.map x = y) (Gval_d A Q S Q K) ∧
      ∀ x, Fn0_d (i.map ω) (i.map ω) x →
        (Tp_projection_d IB (i.map ω) (i.map ω) (i.map Y) (i.map F) (i.map T) x ↔
          ¬ Tp_projection_d IB (i.map ω) (i.map ω) (i.map Y) (i.map F) (i.map S₀) x) := by
  obtain ⟨i,keep,over⟩ := prefix_name_square C lo hi gen small j ground tail genericTail reg edges iso
  obtain ⟨r,rK⟩ := genericTail.inhabited
  obtain ⟨k,kc,kf,ki⟩ := check_map_l tail ZA genericTail rK
  have kg x := (gval_check_map_l tail ZA genericTail rK k kc x (k x)).mpr rfl
  have total := (bound Q S sz tail).truth_l (preserves_zfc_l lo C small) tail genericTail k kg
  obtain ⟨f,mem,inj,onto,eq⟩ := over.symm_l
  let m : FullMap W B := ⟨f,inj,fun a y => by
    obtain ⟨b,rfl⟩ := onto y
    exact (mem b a).symm.trans ⟨fun h => ⟨b,h,rfl⟩, fun ⟨_,hy,he⟩ => inj he ▸ hy⟩⟩
  have keepCheck a : m.map (k a) = i.map a := ((eq a (k a)).mp (kg a)).symm
  obtain ⟨rb,alphabet,words,pos,neg,old⟩ := pair
  have alphW := image_product_l (hEN:=ZW.1) (hPN:=KP.exists_pair (ZF.modelsKP ZW)) k ki kf alphabet
  have disj := disjoint_in_outer (preserves_zfc_l lo C small) ZB i.map i.inj i.full rb.1 alphabet words pos neg old
  refine ⟨i,keep,over,fun x real => ⟨disj x,?_⟩⟩
  intro no
  obtain ⟨y,rfl⟩ := onto x
  have realW : Fn0_d (k ω) (k ω) y :=
    (image_fn0_weak_iff_l (ZF.modelsKP ZW) ZB.1 m.map m.inj m.full).mpr
      (by simpa only [keepCheck] using real)
  have push {t} (branch : Tp_projection_d (kp_pair_l (ZF.modelsKP ZW)) (k ω) (k ω) (k Y) (k F) (k t) y) :
      Tp_projection_d IB (i.map ω) (i.map ω) (i.map Y) (i.map F) (i.map t) (m.map y) := by
    simpa only [keepCheck] using Tp_projection_d.image_l ZW ZB m.map m.inj m.full alphW branch
  exact (total y realW).elim (push (t:=T)) (fun b => (no (push (t:=S₀) b)).elim)

#print axioms wilson_named_pair_on_raised_stage


include ground in
/-- A ground size bound for the actual tail is enough. The preceding
small forcing keeps δ a cardinal; the checked ground tail injection
then supplies a strictly smaller bound in the lower extension. -/
theorem checked_tail_size_below
    {ω δ μ ν Q₀ : M.Domain} (hw : M.IsOmega ω) (hwδ : M.mem ω δ)
    (card : M.IsCardinal (kp_pair_l (ZF.modelsKP Z)) δ)
    (hμ : M.mem μ δ) (hν : M.mem ν δ)
    (lowSize : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) P₀ μ)
    (tailSize : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) Q₀ ν) :
    A.CardinalLess (kp_pair_l (ZF.modelsKP ZA)) (j.map Q₀) (j.map δ) := by
  let IA := kp_pair_l (ZF.modelsKP ZA)
  obtain ⟨p,hp⟩ := small.inhabited
  obtain ⟨v,checks,_,_⟩ := check_map_l lo Z small hp
  have here a : v a = j.map a := (gval_check_map_l lo Z small hp v checks a (j.map a)).mp (ground a)
  have jchecks a s (hs : Check_d M p a s) : Qval_d M P₀ R₀ P₀ H s (j.map a) := here a ▸ checks a s hs
  have cardA := small_cardinal_l lo C small hw hwδ hμ lowSize hp j.map j.inj j.full jchecks card
  obtain ⟨f,hf⟩ := tailSize
  have inj := image_injection_l (hEN:=ZA.1) (hPN:=KP.exists_pair (ZF.modelsKP ZA)) j.map j.inj j.full hf
  have hn := (image_member_l j.map j.inj j.full).mpr hν
  obtain ⟨i,ii⟩ := ZF.exists_inclusionInjection ZA IA (cardA.1.transitive.memberSubset hn)
  refine ⟨ZF.exists_compositionInjection ZA IA inj ii,fun eq => ?_⟩
  obtain ⟨back,hb⟩ := eq.symm ZA IA
  exact ZF.cardinal_not_le_member_l IA ZA cardA hn (ZF.exists_compositionInjection ZA IA hb.1 inj)

#print axioms checked_tail_size_below

section Realized
variable {N : Structure.{v}} {D : Structure.{w}} {E₀ : Structure.{g}}
variable {CN : N.Models ZFC}

include ground tail genericTail in
/-- Exact old-section reading in an actual common ambient. The lower
signs are the literal lower names in the raised collapse; the ground
chart is the restriction of the realized seed chart. In particular, no
cover on a larger final probe and no independently supplied left
square for the raised interpretation are needed. -/
theorem wilson_named_old_section_from_realized_seed
    (reg : Reg_embed_d M P₀ R₀ P₀ P R P F₀)
    (edges : ∀ p q, Entry_d M p q F₀ ↔ M.mem p P₀ ∧ p = q)
    (iso : Miso_over_d B W (Gval_d M P R P G) (fun a => Gval_d A Q S Q K (j.map a)))
    (ZG : E₀.Models ZF) (CD : D.Models ZFC) (outer : FullMap B E₀) (k : FullMap D E₀)
    (b : FullMap M B) (bg : ∀ a, Gval_d M P R P G a (b.map a))
    (J : A.Domain → D.Domain) (el : Elementary A D J)
    {δ T₀ X₀ V : M.Domain} {s W₀ π σ : N.Domain} {j₀ c : M.Domain → N.Domain}
    (h : UltimateL.CaptureModel.Seed C CN δ T₀ j₀ s) (cut : CutCopy M N T₀ j₀ s W₀ π σ c)
    (sc : UltimateL.Intro.SupercompactAt (kp_pair_l (ZF.modelsKP Z)) δ)
    (rank : V_d (kp_pair_l (ZF.modelsKP Z)) δ V) (vt : M.mem V T₀)
    (inside : M.MemberSubset T₀ X₀)
    (tr : N.TransitiveSet (j₀ X₀)) (wX : N.mem W₀ (j₀ X₀))
    (nt : Nonempty {x // M.mem x T₀}) (nx : Nonempty {y // N.mem y (j₀ X₀)})
    (real : FullMap (rt_model_l (j₀ X₀) nx) M)
    (fixedGround : ∀ x (xt : M.mem x T₀), real.map ⟨c x,tr W₀ wX (c x) (cut.inside xt)⟩ = x)
    {B₀ chart : M.Domain} (chartFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) chart X₀ B₀)
    (chartRows : ∀ x (hx : M.mem x X₀),
      Rd_entry_d x (real.map ⟨j₀ x,(Elementary.mem h.el x X₀).mpr hx⟩) chart)
    (right : ∀ x (hx : M.mem x T₀), k.map (J (j.map x)) =
      outer.map (b.map (real.map ⟨j₀ x,(Elementary.mem h.el x X₀).mpr (inside x hx)⟩)))
    {Y ω : M.Domain} (yh : M.mem Y T₀) (wh : M.mem ω T₀) (omegaBelow : M.mem ω δ)
    {δ' Rr X L F T S₀ : A.Domain}
    (pair : GroundPair ZA (j.map ω) Rr X L (j.map Y) F T S₀)
    (bound : WilsonCoverBelow (kp_pair_l (ZF.modelsKP ZA)) δ' (j.map ω) (j.map Y) F T S₀)
    (sz : A.CardinalLess (kp_pair_l (ZF.modelsKP ZA)) Q δ') :
    ∃ i : FullMap A B,
      (∀ x τ, Qval_d M P₀ R₀ P₀ H τ x → Qval_d M P R P G τ (i.map x)) ∧
      let low := fun (t : A.Domain) x => Tp_projection_d IB (i.map (j.map ω)) (i.map (j.map ω))
        (i.map (j.map Y)) (i.map F) (i.map t) x
      let high := fun (t : A.Domain) x => Tp_projection_d (kp_pair_l (ZF.modelsKP ZG)) (k.map (J (j.map ω)))
        (k.map (J (j.map ω))) (k.map (J (j.map Y))) (k.map (J F)) (k.map (J t)) x
      ∀ x, Fn0_d (i.map (j.map ω)) (i.map (j.map ω)) x →
        (high T (outer.map x) ↔ low T x) ∧ (high S₀ (outer.map x) ↔ low S₀ x) := by
  obtain ⟨i,keep,_,comp⟩ := wilson_named_pair_on_raised_stage C lo hi gen small j ground tail genericTail
    reg edges iso pair bound sz
  let p : FullMap (rt_model_l T₀ nt) A :=
    ⟨fun x => j.map x.val,fun _ _ e => Subtype.ext (j.inj e),fun x y =>
      (j.full x.val y).trans ⟨fun ⟨z,hz,eq⟩ => ⟨⟨z,cut.source _ x.property _ hz⟩,hz,eq⟩,
        fun ⟨z,hz,eq⟩ => ⟨z.val,hz,eq⟩⟩⟩
  let raise := i.composed outer
  let targetGround := b.composed outer
  have commutes a : i.map (j.map a) = b.map a := by
    obtain ⟨p,τ,hp,ck,value⟩ := ground a
    have lifted : Gval_d M P R P G a (i.map (j.map a)) := ⟨p,τ,hp.2,ck,keep _ _ value⟩
    exact lifted.unique_l hi Z gen (bg a)
  have left x : raise.map (p.map x) = targetGround.map x.val := congrArg outer.map (commutes x.val)
  obtain ⟨om,num,f,fn,rows⟩ := realized_seed_branch_chart ZG raise targetGround k h cut sc rank vt inside tr wX nt nx
    real fixedGround chartFn chartRows p J left (fun x => right x.val x.property)
    (Y := ⟨Y,yh⟩) (ω := ⟨ω,wh⟩) omegaBelow
  have exactSigns := wilson_exact_signs_on_raised_reals ZA CD ZB ZG i outer k J el pair comp om num fn rows
  refine ⟨i,keep,?_⟩
  intro low high x hx
  exact exactSigns x hx

#print axioms wilson_named_old_section_from_realized_seed
end Realized

end Raised
end UltimateL.Intro.WeakCollapse
