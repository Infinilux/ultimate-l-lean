import UltimateL_WoodinSeedCutForcing

/-! # A shared generic stage on both sides of the bounded seed comparison

Over a set-presented common core, start with a generic on just one outer
model. Its pullback and pushforward determine the other side's actual
generic for the *same* forcing. After a small stage the new common core
again has a set range on both sides and captures all subsets of the
checked bound. Thus the next probe need not be a checked ground poset.
This applies to the common tail, not to the generally larger j-image.
-/
namespace UltimateL.Intro.WeakCollapse

open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing

universe u v w
variable {M : Structure.{u}} {E : Structure.{v}} {F : Structure.{w}}

/-- These are facts about the presented map, not postulated comparison
maps on any subsequent extensions. -/
structure SetCoveredStage (a : FullMap M E) (μ : M.Domain) : Prop where
  setRange : ∃ X, ∀ y, E.mem y X ↔ ∃ x, a.map x = y
  cover : SubsetCover a μ

private theorem chosen_check {S : Structure.{u}} (Z : S.Models ZF)
    {P R z : S.Domain} (O : Cond_order_d S P R z) {G : S.Domain → Prop}
    (gen : Generic_d S P R z G) :
    ∃ j : S.Domain → (extension_l S Z P R z G).Domain, ∀ x, Gval_d S P R z G x (j x) := by
  obtain ⟨b,hb⟩ := gen.inhabited
  obtain ⟨j,jc,_,_⟩ := check_map_l O Z gen hb
  exact ⟨j,fun x => (gval_check_map_l O Z gen hb j jc x (j x)).mpr rfl⟩

variable (Z : M.Models ZF) (ZE : E.Models ZF) (ZF' : F.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

private theorem lift_covered_stage (a : FullMap M E) {ω μ P R z : M.Domain}
    (stage : SetCoveredStage a μ) (hw : M.IsOmega ω) (hm : M.IsInfiniteCardinal I ω μ)
    (size : M.CardinalLessOrEqual I P μ) (O : Cond_order_d M P R z)
    {H : E.Domain → Prop} (g : Generic_d E (a.map P) (a.map R) (a.map z) H)
    {G : M.Domain → Prop} (same : H ∘ a.map = G)
    (l : M.Domain → (extension_l M Z P R z G).Domain) (gl : ∀ x, Gval_d M P R z G x (l x))
    (m : E.Domain → (extension_l E ZE (a.map P) (a.map R) (a.map z) H).Domain)
    (gm : ∀ x, Gval_d E (a.map P) (a.map R) (a.map z) H x (m x)) :
    ∃ i : FullMap (extension_l M Z P R z G) (extension_l E ZE (a.map P) (a.map R) (a.map z) H),
      SetCoveredStage i (l μ) ∧ (∀ x, i.map (l x) = m (a.map x)) ∧
      ∀ t x, Qval_d M P R z G t x → Qval_d E (a.map P) (a.map R) (a.map z) H (a.map t) (i.map x) := by
  subst G
  obtain ⟨X,range⟩ := stage.setRange
  obtain ⟨i,Y,ran,com,val⟩ := common_set_lift_of_set_range Z ZE a O g range l gl m gm
  obtain ⟨f,hf⟩ := Structure.Equinumerous.refl Z I μ
  exact ⟨i,⟨⟨Y,ran⟩,common_small_subsetCover Z ZE a O g stage.cover hw hm size ⟨f,hf.1⟩
    l gl m gm i com⟩,com,val⟩

/-- Given only the left outer generic for a forcing on the common
stage, produce the right generic and the two new set-presented full
inclusions. Both identify every value of a common name, not only
checks, and both retain the small-subset cover needed for the next
probe. No lift of the elementary embedding through its whole image
poset is assumed or concluded. -/
theorem shared_small_stage (a : FullMap M E) (b : FullMap M F) {ω μ P R z : M.Domain}
    (left : SetCoveredStage a μ) (right : SetCoveredStage b μ)
    (hw : M.IsOmega ω) (hm : M.IsInfiniteCardinal I ω μ)
    (size : M.CardinalLessOrEqual I P μ) (O : Cond_order_d M P R z)
    {H : E.Domain → Prop} (g : Generic_d E (a.map P) (a.map R) (a.map z) H) :
    let G := H ∘ a.map
    let K := Em_generic_d b.map G
    let L := extension_l M Z P R z G
    let A := extension_l E ZE (a.map P) (a.map R) (a.map z) H
    let B := extension_l F ZF' (b.map P) (b.map R) (b.map z) K
    Generic_d M P R z G ∧ Generic_d F (b.map P) (b.map R) (b.map z) K ∧ K ∘ b.map = G ∧
    ∃ (l : M.Domain → L.Domain) (m : E.Domain → A.Domain) (n : F.Domain → B.Domain)
      (i : FullMap L A) (k : FullMap L B),
      (∀ x, Gval_d M P R z G x (l x)) ∧ (∀ x, Gval_d E (a.map P) (a.map R) (a.map z) H x (m x)) ∧
      (∀ x, Gval_d F (b.map P) (b.map R) (b.map z) K x (n x)) ∧
      SetCoveredStage i (l μ) ∧ SetCoveredStage k (l μ) ∧
      (∀ d, i.map (l d) = m (a.map d) ∧ k.map (l d) = n (b.map d)) ∧
      ∀ t x, Qval_d M P R z G t x →
        Qval_d E (a.map P) (a.map R) (a.map z) H (a.map t) (i.map x) ∧
        Qval_d F (b.map P) (b.map R) (b.map z) K (b.map t) (k.map x) := by
  intro G K L A B
  have gM := g.ground_pull_l (ZF.modelsKP Z) ZE.1 a.map a.inj a.full
  obtain ⟨gF,same⟩ := subsetCover_push_generic Z ZF' b (subsetCover_small Z ZF' b right.cover size) gM
  have oE := image_cond_order_l (ZF.modelsKP Z) ZE.1 a.map a.inj a.full O
  have oF := image_cond_order_l (ZF.modelsKP Z) ZF'.1 b.map b.inj b.full O
  obtain ⟨l,gl⟩ := chosen_check Z O gM
  obtain ⟨m,gm⟩ := chosen_check ZE oE g
  obtain ⟨n,gn⟩ := chosen_check ZF' oF gF
  obtain ⟨i,ci,comi,vali⟩ := lift_covered_stage Z ZE a left hw hm size O g rfl l gl m gm
  obtain ⟨k,ck,comk,valk⟩ := lift_covered_stage Z ZF' b right hw hm size O gF same l gl n gn
  exact ⟨gM,gF,same,l,m,n,i,k,gl,gm,gn,ci,ck,fun d => ⟨comi d,comk d⟩,
    fun t x v => ⟨vali t x v,valk t x v⟩⟩

/-- A ground realization of the target cut gives a direct map on *all*
target-cut names, not just names from the smaller copied core. Start
with the actual outer generic. The restricted target generic is
exactly the pushforward of the core generic, since every accepted
condition lies in the shared carrier. The two lifted maps have new
set ranges, so this same triangle can be iterated for a tail or probe.
No cardinal hypothesis is needed for this direction of inclusion. -/
theorem realized_stage_triangle (b : FullMap M E) (k : FullMap E F)
    (ranB : ∃ X, ∀ y, E.mem y X ↔ ∃ x, b.map x = y)
    (ranK : ∃ X, ∀ y, F.mem y X ↔ ∃ x, k.map x = y)
    {P R z : M.Domain} (O : Cond_order_d M P R z) {H : F.Domain → Prop}
    (g : Generic_d F (k.map (b.map P)) (k.map (b.map R)) (k.map (b.map z)) H) :
    let K := H ∘ k.map
    let G := K ∘ b.map
    let A := extension_l M Z P R z G
    let B := extension_l E ZE (b.map P) (b.map R) (b.map z) K
    let C := extension_l F ZF' (k.map (b.map P)) (k.map (b.map R)) (k.map (b.map z)) H
    Generic_d M P R z G ∧ Generic_d E (b.map P) (b.map R) (b.map z) K ∧
    Em_generic_d b.map G = K ∧
    ∃ (l : M.Domain → A.Domain) (m : E.Domain → B.Domain) (n : F.Domain → C.Domain)
      (i : FullMap A B) (h : FullMap B C),
      (∀ t, Gval_d M P R z G t (l t)) ∧
      (∀ t, Gval_d E (b.map P) (b.map R) (b.map z) K t (m t)) ∧
      (∀ t, Gval_d F (k.map (b.map P)) (k.map (b.map R)) (k.map (b.map z)) H t (n t)) ∧
      (∃ X, ∀ y, B.mem y X ↔ ∃ x, i.map x = y) ∧ (∃ X, ∀ y, C.mem y X ↔ ∃ x, h.map x = y) ∧
      (∀ x, i.map (l x) = m (b.map x)) ∧ (∀ v, h.map (m v) = n (k.map v)) ∧
      (∀ t x, Qval_d M P R z G t x → Qval_d E (b.map P) (b.map R) (b.map z) K (b.map t) (i.map x)) ∧
      ∀ t x, Qval_d E (b.map P) (b.map R) (b.map z) K t x →
        Qval_d F (k.map (b.map P)) (k.map (b.map R)) (k.map (b.map z)) H (k.map t) (h.map x) := by
  intro K G A B C
  have O₁ := image_cond_order_l (ZF.modelsKP Z) ZE.1 b.map b.inj b.full O
  have O₂ := image_cond_order_l (ZF.modelsKP ZE) ZF'.1 k.map k.inj k.full O₁
  have g₁ := g.ground_pull_l (ZF.modelsKP ZE) ZF'.1 k.map k.inj k.full
  have g₀ := g₁.ground_pull_l (ZF.modelsKP Z) ZE.1 b.map b.inj b.full
  have exactG : Em_generic_d b.map G = K := by
    funext y
    apply propext
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ht
    · intro hy
      obtain ⟨t,_,rfl⟩ := (b.full P y).mp (g₁.proper y hy).1
      exact ⟨t,hy,rfl⟩
  obtain ⟨l,gl⟩ := chosen_check Z O g₀
  obtain ⟨m,gm⟩ := chosen_check ZE O₁ g₁
  obtain ⟨n,gn⟩ := chosen_check ZF' O₂ g
  obtain ⟨_,rb⟩ := ranB
  obtain ⟨_,rk⟩ := ranK
  obtain ⟨i,X,ri,ci,vi⟩ := common_set_lift_of_set_range Z ZE b O g₁ rb l gl m gm
  obtain ⟨h,Y,rh,ch,vh⟩ := common_set_lift_of_set_range ZE ZF' k O₁ g rk m gm n gn
  exact ⟨g₀,g₁,exactG,l,m,n,i,h,gl,gm,gn,⟨X,ri⟩,⟨Y,rh⟩,ci,ch,vi,vh⟩

#print axioms realized_stage_triangle
#print axioms shared_small_stage

end UltimateL.Intro.WeakCollapse
