import UltimateL_WoodinIssue30LiftOrdinaryTail
/-! # A single literal tail above the two matched front extensions. -/
namespace UltimateL.Intro.WeakCollapse.Steel66
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
open Steel67 FiniteShell Relative ProductLevy
namespace SmallStep
open OrdinaryTailProof
variable {B M N : Structure.{0}} (c : B.Models ZFC) (C : M.Models ZFC)
  (D : N.Models ZFC) (p : FullMap B M) (q : FullMap B N)
  {w κ Ω A P R K Q S U V : B.Domain} {f : M.Domain → Prop} {g : N.Domain → Prop}
local_alias "z" => ZFC.models_zf_l c
local_alias "Z" => ZFC.models_zf_l C
local_alias "W" => ZFC.models_zf_l D
local_alias "k₀" => ZF.modelsKP z
local_alias "k" => ZF.modelsKP Z
local_alias "l" => ZF.modelsKP W
local_alias "E" => extension_l M Z (p.map P) (p.map R) (p.map P) f
local_alias "F" => extension_l N W (q.map P) (q.map R) (q.map P) g
variable (hw : B.IsOmega w) (ord : B.IsOrdinal Ω) (ko : B.mem κ Ω)
  (base : Levy z w κ A P R) (high : Levy z w Ω K Q S)
  (gen : Generic_d M (p.map P) (p.map R) (p.map P) f)
  (gen' : Generic_d N (q.map P) (q.map R) (q.map P) g)
  (iso : SameExtension Z W p q P R f g)

variable {t : B.Domain → Prop}

include hw ord ko base high gen in
theorem splice_one
    (i : FullMap M E) (own : ∀ a, Gval_d M (p.map P) (p.map R) (p.map P) f a (i.map a))
    (tail : OrdinaryTail (M:=B) A Q U V)
    (h : Generic_d E ((p.composed i).map U) ((p.composed i).map V)
      ((p.composed i).map U) (Em_generic_d (p.composed i).map t)) :
    ∃ H, Generic_d M (p.map Q) (p.map S) (p.map Q) H ∧
      Split (p.map P) (p.map U) f (Em_generic_d p.map t) H ∧
      Miso_over_d (extension_l M Z (p.map Q) (p.map S) (p.map Q) H)
        (extension_l E (preserves_zf_l (Levy.poset Z (levy_image z Z p hw base)) Z gen)
          ((p.composed i).map U) ((p.composed i).map V) ((p.composed i).map U)
          (Em_generic_d (p.composed i).map t))
        (fun a => Gval_d M (p.map Q) (p.map S) (p.map Q) H (p.map a))
        (fun a => Gval_d E ((p.composed i).map U) ((p.composed i).map V) ((p.composed i).map U)
          (Em_generic_d (p.composed i).map t) ((p.composed i).map a)) := by
  have nlo := levy_image z Z p hw base
  have nhi := levy_image z Z p hw high
  have hw' := image_omega_kp_l p.map p.inj p.full z k hw
  have ok' := image_ordinal_l p.map p.inj p.full z.1 (fun _ => KP.mem_minimal_exists_d k)
    (ord.mem ko)
  have inc := (image_subset_iff_l p.map p.inj p.full).mpr (ord.transitive _ ko)
  rw [←em_comp p i] at h
  obtain ⟨H,gg,cut,hit⟩ := join_generic C nlo nhi (tail_image z Z p tail) gen hw' ok' inc i own h
  rw [em_comp p i] at hit
  exact ⟨H,gg,cut,hit.comp_l p.map⟩

include hw base high gen in
theorem tail_choice (count : ∃ e : Nat → M.Domain, Function.Surjective e)
    (i : FullMap M E) (tail : OrdinaryTail (M:=B) A Q U V) :
    ∃ t : B.Domain → Prop, Generic_d E ((p.composed i).map U) ((p.composed i).map V)
      ((p.composed i).map U) (Em_generic_d (p.composed i).map t) := by
  obtain ⟨enum,onto⟩ := count
  obtain ⟨a,all⟩ := extension_countable_l Z
    (B:=p.map P) (R:=p.map R) (z:=p.map P) (G:=f) enum onto
  obtain ⟨b,hb⟩ := KP.exists_empty k₀
  have hp : B.mem b Q := (high.conditions b).mpr
    ⟨ZF.fn_empty_l (kp_pair_l k₀) z hw hb,fun _ _ ⟨u,_,hu⟩ => (hb u hu).elim⟩
  have hu := (tail.conditions b).mpr ⟨hp,fun u h => (hb u h).elim⟩
  have ze := preserves_zf_l (Levy.poset Z (levy_image z Z p hw base)) Z gen
  have ot := image_cond_order_l k₀ ze.1 (p.composed i).map (p.composed i).inj
    (p.composed i).full (tail.poset c)
  obtain ⟨G,gg,_⟩ := internal_generic_l ot a all ((p.composed i).mem.mpr hu)
    (fun e => KP.mem_irrefl_d k₀ U ((p.composed i).inj e ▸ hu))
  refine ⟨G ∘ (p.composed i).map,?_⟩
  rw [em_comap (p.composed i) (A:=U) (fun _ h => (gg.proper _ h).1)]
  exact gg

theorem em_comap_inv (s : B.Domain → Prop) : Em_generic_d p.map s ∘ p.map = s :=
  funext fun _ => propext (em_at p)

include hw ord ko base high gen gen' iso in
set_option maxHeartbeats 1750000 in
theorem splice_joint (count : ∃ e : Nat → M.Domain, Function.Surjective e) :
    ∃ H G, Generic_d M (p.map Q) (p.map S) (p.map Q) H ∧
      Generic_d N (q.map Q) (q.map S) (q.map Q) G ∧
      SameExtension Z W p q Q S H G ∧ Covers z W p q w Ω κ H G ∧ Covers z Z q p w Ω κ G H := by
  have op := Levy.poset Z (levy_image z Z p hw base)
  have oq := Levy.poset W (levy_image z W q hw base)
  obtain ⟨i,gi⟩ := check_embedding Z op gen
  obtain ⟨j,gj⟩ := check_embedding W oq gen'
  obtain ⟨U,V,tail⟩ := ordinary_tail_exists c A Q
  obtain ⟨t,ht⟩ := tail_choice c C p hw base high gen count i tail
  obtain ⟨t',all⟩ := lift_tail z Z W p q op gen oq gen' iso i gi j gj (tail.poset c) ht
  obtain ⟨H,hH,left,il⟩ := splice_one c C p hw ord ko base high gen i gi tail ht
  obtain ⟨G,hG,right,ir⟩ := splice_one c D q hw ord ko base high gen' j gj tail t'
  have l := split_pull p left
  have r := split_pull q right
  rw [em_comap_inv p t] at l
  rw [em_comap_inv q t] at r
  refine ⟨H,G,hH,hG,il.trans_l (Miso_over_d.trans_l all ir.symm_l),?_,?_⟩
  · exact cover_of_common_tail c D p q hw ord ko base high hG (front_of_same Z W p q op gen iso)
      right.front (fun u h => (gen.proper _ h).1) l r
  · exact cover_of_common_tail c C q p hw ord ko base high hH
      (front_of_same W Z q p oq gen' (Miso_over_d.symm_l iso))
      left.front (fun u h => (gen'.proper _ h).1) r l

#print axioms splice_one
#print axioms tail_choice
#print axioms splice_joint
end SmallStep
end UltimateL.Intro.WeakCollapse.Steel66
