import UltimateL_Intro_WeakQuery
import UltimateL_FMW
import YesMetaZFC.Model.Forcing.Collapse.ProductRankAbsorption

/-! # Canonical collapse tests for the reverse inclusion of Woodin 4.9(2)

It suffices to construct complementing trees against cofinally many
canonical finite-sequence collapses, not every internal forcing.
The old forcing extension embeds over all ground checks into a suitable
collapse extension. For a fixed old real, a projected branch from the
latter reflects along this embedding by the section-rank theorem.

This supplies an implication for the reverse trace inclusion, not the
existence of complementing trees for the relative ordinal-code queries.
-/

namespace UltimateL.Intro.WeakCollapse

open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing

universe u

variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- Work below an actually accepted condition using the literal cone.
The old extension is unchanged up to its membership isomorphism over
all ground check values. The cone carries the restricted order. -/
private theorem generic_cone {P U : M.Domain} {H : M.Domain → Prop}
    (O : Cond_order_d M P U P) (g : Generic_d M P U P H)
    {b : M.Domain} (hb : H b) :
    ∃ Q S, M.MemberSubset Q P ∧
      ∃ _L : Cond_order_d M Q S Q,
      ∃ K : M.Domain → Prop, Generic_d M Q S Q K ∧ K b ∧
        (∀ q, M.mem q Q → Entry_d M q b S) ∧
        Miso_over_d (extension_l M Z Q S Q K) (extension_l M Z P U P H)
          (Gval_d M Q S Q K) (Gval_d M P U P H) := by
  have hZF := Z
  have ext := Z.1
  obtainₛ Q, hQ := ⟪q ∈ P | Below_d(P,U,P,q,b)⟫
  have cone q : M.mem q Q ↔ Below_d M P U P q b :=
    (hQ q).trans ⟨And.right,fun h => ⟨h.1,h⟩⟩
  have sub : M.MemberSubset Q P := fun q hq => ((cone q).mp hq).1
  have nz q (hq : M.mem q Q) : q ≠ Q :=
    fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) Q (eq ▸ hq)
  obtainₛ S,_rel,hS := ⟪q, r ∈ Q | entry_sat_l(q,r,U)⟫ using I
  have L : Cond_order_d M Q S Q := ⟨
    fun q hq => (hS q q).mpr ⟨hq,hq,O.refl q (sub q hq)⟩,
    fun a d e ha hd he ad de => (hS a e).mpr ⟨ha,he,
      O.trans a d e (sub a ha) (sub d hd) (sub e he)
        ((hS a d).mp ad).2.2 ((hS d e).mp de).2.2⟩,
    fun q _ qQ => (nz Q ((hS q Q).mp qQ).2.1 rfl).elim⟩
  have OC : Cond_order_d M Q U P := ⟨fun q hq => O.refl q (sub q hq),
    fun a d e ha hd he ad de => O.trans a d e (sub a ha) (sub d hd) (sub e he) ad de,
    fun q hq => O.zero q (sub q hq)⟩
  obtainₛ F,_rel,hF := ⟪q, r ∈ Q | q = r⟫ using I
  have eq {q r} (qr : Entry_d M q r F) : q = r := ((hF q r).mp qr).2.2
  have hqF q (hq : M.mem q Q) : Entry_d M q q F := (hF q q).mpr ⟨hq,hq,rfl⟩
  have functional q r s (qr : Entry_d M q r F) (qs : Entry_d M q s F) : r = s := (eq qr).symm.trans (eq qs)
  have map : Dmap_d Q S Q Q U P F := dmap_of_order_l OC
    (fun q hq _ => ⟨q,hqF q hq⟩)
    (fun q r qr => ⟨⟨((hF q r).mp qr).1,nz q ((hF q r).mp qr).1⟩,
      ((hF q r).mp qr).2.1,((cone r).mp ((hF q r).mp qr).2.1).2.1⟩) functional
    (fun p q x y px qy => (eq px) ▸ (eq qy) ▸
      ((hS p q).trans ⟨fun h => h.2.2,fun h => ⟨((hF p x).mp px).1,((hF q y).mp qy).1,h⟩⟩).symm)
    (fun x hx _ => ⟨x,x,hqF x hx,OC.refl x hx⟩)
  let reg := map.cone_regular_l O (g.proper b hb).1 cone
  have dense q (hq : Below_d M P U P q b) : ∃ p r, Entry_d M p r F ∧ Entry_d M r q U :=
    ⟨q,q,hqF q ((cone q).mpr hq),O.refl q hq.1⟩
  have bQ := (cone b).mpr (below_refl_l O (g.proper b hb).1 (g.proper b hb).2)
  let K := Pull_generic_d M F H
  have hKb : K b := ⟨b,hqF b bQ,hb⟩
  have k := reg_generic_l L O Z reg g ⟨b,hKb⟩
  exact ⟨Q,S,sub,L,K,k,hKb,fun q hq => (hS _ _).mpr ⟨hq,bQ,((cone q).mp hq).2.2⟩,
    reg.dense_ground_l Z L O functional g hb dense⟩

/-- Every actual extension for a ground poset of size at most κ embeds
over every ground check into some canonical κ-collapse extension. -/
theorem extension_embeds_in_collapse {P U B T w κ : M.Domain} {H : M.Domain → Prop}
    (count : ∃ e : Nat → M.Domain, Function.Surjective e)
    (O : Cond_order_d M P U P) (g : Generic_d M P U P H)
    (hw : M.IsOmega w) (big : M.IsUncountableCardinal I w κ)
    (size : M.CardinalLessOrEqual I P κ)
    (space : Fseq_space_d I w κ B) (L : Cond_order_d M B T B)
    (order : ∀ p q, Entry_d M p q T ↔ M.mem p B ∧ M.mem q B ∧ M.MemberSubset q p) :
    ∃ K : M.Domain → Prop, Generic_d M B T B K ∧
      ∃ e : FullMap (extension_l M Z P U P H) (extension_l M Z B T B K),
        ∀ x y, Gval_d M P U P H x y → Gval_d M B T B K x (e.map y) := by
  obtain ⟨b,hb⟩ := g.inhabited
  obtain ⟨Q,S,sub,oq,J,qg,jb,top,cone⟩ := generic_cone C O g hb
  let E := extension_l M Z Q S Q J
  let ZE := preserves_zf_l oq Z qg
  obtain ⟨j,checks,jfull,ji⟩ := check_map_l oq Z qg jb
  have tailOrder := image_cond_order_l (ZF.modelsKP Z) ZE.1 j ji jfull L
  obtain ⟨o,empty,ho⟩ := hw.1.1
  have ob : M.mem o B := (space o).mpr ⟨o,ho,ds_empty_fun_l I empty⟩
  have positive : E.mem (j o) (j B) := (image_member_l j ji jfull).mpr ob
  obtain ⟨s,onto⟩ := count
  obtain ⟨enum,en⟩ := extension_countable_l Z (B := Q) (R := S) (z := Q) (G := J) s onto
  obtain ⟨V,vg,_⟩ := internal_generic_l tailOrder enum en positive
    (fun eq => KP.mem_irrefl_d (ZF.modelsKP ZE) (j B) (eq ▸ positive))
  obtain ⟨ι,inj⟩ := ZF.exists_inclusionInjection Z I sub
  obtain ⟨_,sizeWitness⟩ := size
  have qsize := ZF.exists_compositionInjection Z I inj sizeWitness
  obtain ⟨K,kg,iso⟩ := fseq_pair_absorption_l C oq L hw big qsize space order top qg jb j checks
    (fun _ _ _ _ => Iff.rfl) tailOrder vg
  obtain ⟨i,ii,ifull,fixed,_⟩ := iso.realize_l ZE tailOrder vg (preserves_zf_l L Z kg).1
  obtain ⟨f,mem,fi,onto,over⟩ := cone.symm_l
  have full a y : (extension_l M Z B T B K).mem y (i (f a)) ↔
      ∃ x, (extension_l M Z P U P H).mem x a ∧ i (f x) = y := by
    constructor
    · intro hy
      obtain ⟨q,hq,rfl⟩ := (ifull (f a) y).mp hy
      obtain ⟨x,rfl⟩ := onto q
      exact ⟨x,(mem x a).mpr hq,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact (ifull _ _).mpr ⟨f x,(mem x a).mp hx,rfl⟩
  refine ⟨K,kg,⟨i ∘ f,ii.comp fi,full⟩,fun x y hy => ?_⟩
  have qval := (over x y).mp hy
  have eq := (gval_check_map_l oq Z qg jb j checks x (f y)).mp qval
  change Gval_d M B T B K x (i (f y))
  rw [←eq]
  exact (fixed x (i (j x))).mpr rfl

/-- Fixed ground trees that cover all reals in a sufficiently large
canonical collapse cover all reals in the smaller forcing's extensions. -/
theorem force_cover_of_collapse {P U B T w κ H Y F T₀ T₁ : M.Domain}
    (count : ∃ e : Nat → M.Domain, Function.Surjective e)
    (O : Cond_order_d M P U P) (hw : M.IsOmega w)
    (big : M.IsUncountableCardinal I w κ) (size : M.CardinalLessOrEqual I P κ)
    (space : Fseq_space_d I w κ B) (L : Cond_order_d M B T B)
    (order : ∀ p q, Entry_d M p q T ↔ M.mem p B ∧ M.mem q B ∧ M.MemberSubset q p)
    (pair : M.IsCartesianProduct I Y w H) (words : Fseq_space_d I w Y F)
    (pos : Tree_d F T₀) (neg : Tree_d F T₁)
    (cover : Cr_force_cover_d (M := M) B T w Y F T₀ T₁) :
    Cr_force_cover_d (M := M) P U w Y F T₀ T₁ := by
  intro p hp _
  let fields : Fin 5 → M.Domain := fun i => [w,Y,F,T₀,T₁].get i
  obtain ⟨τ,check⟩ := Classical.axiomOfChoice (fun i =>
    (zf_check_l M Z hp (fields i)).imp fun _ h => h.1)
  have names i : Name_d M P (τ i) := check_name_l M (check_range_l M Z) hp (check i)
  refine ⟨τ,check,forces_countable C O count cr_tree_total_m cr_tree_total_m_freeClosed τ names hp ?_⟩
  intro J g gp η value
  obtain ⟨K,kg,e,over⟩ := extension_embeds_in_collapse C count O g hw big size space L order
  let CE := preserves_zfc_l O C g
  let ZN := preserves_zf_l L Z kg
  obtain ⟨j,ck,jfull,ji⟩ := check_map_l O Z g gp
  have jg x := (gval_check_map_l O Z g gp j ck x (j x)).mpr rfl
  have cover' := cover.truth_l C L kg (e.map ∘ j) (fun x => over x (j x) (jg x))
  have hwE := image_omega_kp_l j ji jfull Z (ZF.modelsKP (ZFC.models_zf_l CE)) hw
  have pull := cover'.reflect_l CE ZN e.map e.inj e.full hwE
    (image_omega_kp_l e.map e.inj e.full (ZFC.models_zf_l CE) (ZF.modelsKP ZN) hwE)
    (image_product_l j ji jfull pair) (image_fseq_l Z (ZFC.models_zf_l CE) j ji jfull hw hwE words)
    (image_tree_l j ji jfull pos) (image_tree_l j ji jfull neg)
  have same i : η.bound i = j (fields i) := qval_unique_l (value i) (ck _ _ (check i))
  have feq : η.bound = fun i => [j w,j Y,j F,j T₀,j T₁].get i :=
    funext (Fin.cases (same 0) (Fin.cases (same 1) (Fin.cases (same 2)
      (Fin.cases (same 3) (Fin.cases (same 4) (fun i => i.elim0))))))
  exact (cr_tree_total_sat_l (ZFC.models_zf_l CE) η).mpr (feq.symm ▸ pull)

/-- At cofinally many uncountable κ, the tree projections give the target
set and its complement in the ground and cover after the canonical
finite-sequence collapse of κ. No condition for any other poset is
built into this premise. -/
def CollapseProbes (w A : M.Domain) : Prop :=
  ∀ α, M.IsOrdinal α → ∃ κ, M.mem α κ ∧ M.IsUncountableCardinal I w κ ∧
    ∀ B T, Fseq_space_d I w κ B → Cond_order_d M B T B →
    (∀ p q, Entry_d M p q T ↔ M.mem p B ∧ M.mem q B ∧ M.MemberSubset q p) →
    ∃ H Y F T₀ T₁, M.IsOrdinal H ∧ M.IsCartesianProduct I Y w H ∧
      Fseq_space_d I w Y F ∧ Tree_d F T₀ ∧ Tree_d F T₁ ∧
      (∀ x, Fn0_d w w x → (Tp_projection_d I w w Y F T₀ x ↔ M.mem x A) ∧
        (Tp_projection_d I w w Y F T₁ x ↔ ¬ M.mem x A)) ∧
      Cr_force_cover_d (M := M) B T w Y F T₀ T₁

/-- The arbitrary-poset part of the FMW tree condition is discharged by
canonical-collapse probes in an externally countable ZFC model. -/
theorem tree_ub_of_collapse_probes {w A : M.Domain}
    (count : ∃ e : Nat → M.Domain, Function.Surjective e)
    (hw : M.IsOmega w) (probe : CollapseProbes C w A) : TreeUB Z w A := by
  intro P U O
  obtain ⟨α,g,oα,fg,onto⟩ := ZFC.ordinal_enum_l C I P
  obtain ⟨κ,ακ,card,probes⟩ := probe α oα
  obtain ⟨f,fi⟩ := ZFC.surjection_bound_l I C fg onto
  obtain ⟨j,ji⟩ := ZF.exists_inclusionInjection Z I (card.1.1.transitive α ακ)
  have size := ZF.exists_compositionInjection Z I fi ji
  obtain ⟨B,T,space,ord,order⟩ := fseq_collapse_order_l Z hw κ
  obtain ⟨H,Y,F,T₀,T₁,oh,pair,words,pos,neg,ground,cover⟩ := probes B T space ord order
  exact ⟨H,Y,F,T₀,T₁,oh,pair,words,pos,neg,ground,
    force_cover_of_collapse C count O hw card size space ord order pair words pos neg cover⟩

section Query
variable {w R Γ S : M.Domain}
    (real : Baire_d I w R) (good : TopGamma (M := M) w R Γ)
    (seed : Seed (M := M) Γ R S)

include real good in
theorem trace_of_collapse_probes
    (count : ∃ e : Nat → M.Domain, Function.Surjective e)
    (probe : AllOutputs Z seed (CollapseProbes C w)) : Trace (M := M) R Γ := by
  apply (trace_iff_queries Z real good seed).mpr
  intro b hb o ho a out
  exact tree_top Z C real (tree_ub_of_collapse_probes C count real.1 (probe b hb o ho a out))

end Query

/-- Exactly the remaining canonical tree construction in the actual
Lévy extension of the ground in Woodin 4.9(2). -/
def GenerateCollapseProbes (c : Context.{u}) : Prop :=
  ∀ h : Collapse c, let D := Collapse.extension c h
    let W := Collapse.zf c h
    let CD := preserves_zfc_l (h.levy.poset _) c.C h.generic
    ∀ w' R' Γ' : D.Domain, Baire_d (kp_pair_l (ZF.modelsKP W)) w' R' →
      TopGamma (M := D) w' R' Γ' →
      ∃ S : D.Domain, ∃ seed : Seed (M := D) Γ' R' S,
        AllOutputs W seed (CollapseProbes CD w')

/-- The sole outstanding probe construction suffices for the 4.9(2)
field used by Poveda; the other trace inputs are untouched. -/
theorem test_of_generate_collapse_probes (c : Context.{u})
    (generate : GenerateCollapseProbes c) : Test c := by
  intro h w' R' Γ' real good
  obtain ⟨S,seed,probes⟩ := generate h w' R' Γ' real good
  obtain ⟨l,onto⟩ := c.count
  have dcount := extension_countable_l (ZFC.models_zf_l c.C) (B := h.P) (R := h.U) (z := h.P) (G := h.H) l onto
  exact trace_of_collapse_probes (preserves_zfc_l (h.levy.poset _) c.C h.generic)
    real good seed dcount probes

#print axioms extension_embeds_in_collapse
#print axioms force_cover_of_collapse
#print axioms tree_ub_of_collapse_probes
#print axioms trace_of_collapse_probes
#print axioms test_of_generate_collapse_probes

end UltimateL.Intro.WeakCollapse
