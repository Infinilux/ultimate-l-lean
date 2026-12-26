import UltimateL_CaptureNamed
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalUltrapowerRank

namespace UltimateL.CaptureModel
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Stationary
open UltimateL.Prelim

universe u
variable {M : Structure.{u}} {r : M.Domain → M.Domain → Prop}
    {n m k : Nat} {A X Y U x y z ω κ W R G B T D : M.Domain}

open YesMetaZFC.SetTheory.LargeCardinal
universe v
variable {N : Structure.{v}} {C : M.Models ZFC} {CN : N.Models ZFC}
    {δ b θ E F V S : M.Domain} {j : M.Domain → N.Domain}
local notation "Z" => ZFC.models_zf_l C
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))
local notation "ZN" => ZFC.models_zf_l CN
local notation "J" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CN))

/-- The properties of the usual seed [id] that are used below.
They are proved from an internal fine normal ultrafilter, with no
external well-foundedness assumption on the ultrapower. -/
structure Seed (C' : M.Models ZFC) (CN' : N.Models ZFC) (δ T : M.Domain)
    (j : M.Domain → N.Domain) (s : N.Domain) : Prop where
  el : Elementary M N j
  image : ∀ y, N.mem y s ↔ ∃ x, M.mem x T ∧ j x = y
  small : N.CardinalLess (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CN'))) s (j δ)
  trace : ∀ q, ∃ A, Sub M A T ∧ ∀ x, M.mem x T → (N.mem (j x) q ↔ M.mem x A)
  full : ∀ X, M.CardinalLess (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C'))) X δ →
    ∀ y, N.mem y (j X) ↔ ∃ x, M.mem x X ∧ j x = y

section
variable {𝒞 : OrderedPairConvention} (ii : 𝒞.Interpretation M)
set_predicate SizeBound / sizeBoundCode (S δ) in M using ii :=
  ⟪∀ Y ∈ S, Formula.satisfies_cardinalLess_iff(Y,δ)⟫
end

theorem Elementary.size (el : Elementary M N j) (K : M.Models KP) (L : N.Models KP)
    (bd : SizeBound (kp_pair_l K) S δ) :
    SizeBound (kp_pair_l L) (j S) (j δ) := by
  let φ : Formula 1 2 := sizeBoundCode (𝒞 := kpair_convention_l) (.bound 0) (.bound 1)
  let ρ : Env M 2 := ⟨push S (fun _ => δ),fun _ => S⟩
  let η : Env N 2 := ⟨fun i => j (ρ.bound i),fun _ => j S⟩
  exact (sizeBoundCode_sat_l (kp_pair_l L) L.1 η (.bound 0) (.bound 1)).mp
    ((el φ (by simp -implicitDefEqProofs [φ]) ρ η (fun _ => rfl)).mpr
      ((sizeBoundCode_sat_l (kp_pair_l K) K.1 ρ (.bound 0) (.bound 1)).mpr bd))

section
variable (h : FineNormal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) δ T S U)
local notation "Q" => nu_structure_l I (And.left h.ultra) Z
local notation "L" => nu_models_zfc_l C h.ultra
local notation "q" => nu_class_l I (And.left h.ultra)
local notation "Im" => Nu_image_d I (And.left h.ultra)

include h in
theorem fiber_image {f : Nu_rep_m I S}
    (large : LargeFiber I U f.graph x) : Im x (q f) := by
  obtain ⟨B,hb,v⟩ := large
  obtain ⟨g,c⟩ := nu_const_exists_l I (κ := S) Z x
  exact ⟨g,c,(nu_class_eq_l I h.ultra.1 g f).mpr
    ⟨B,hb,fun i hi => ⟨x,x,c i (h.ultra.1.1 _ hb _ hi),v i hi,rfl⟩⟩⟩

include h in
theorem small_image {X : M.Domain} (sm : M.CardinalLess I X δ)
    {p : (Q).Domain} (ip : Im X p) (y : (Q).Domain) :
    (Q).mem y p ↔ ∃ x, M.mem x X ∧ Im x y := by
  obtain ⟨g,c,rfl⟩ := ip
  refine Quotient.inductionOn y (fun f => ?_)
  constructor
  · rintro ⟨B,hb,point⟩
    apply Classical.byContradiction
    intro no
    obtain ⟨e,empty⟩ := KP.exists_empty (ZF.modelsKP Z)
    obtain ⟨D,hd,avoid⟩ := h.avoid_window (f := f.graph) (X := e) C sm
      (fun x hx u => (no ⟨x,hx,fiber_image (C := C) h u⟩).elim)
    obtain ⟨i,ib,id⟩ := h.common hb hd
    obtain ⟨x,z,r,s,xz⟩ := point i ib
    have eq := g.function.2 _ _ _ s (c _ (h.ultra.1.1 _ hb _ ib))
    exact empty x (avoid i id x (eq ▸ xz) r)
  · rintro ⟨x,hx,u⟩
    exact (nu_image_member_l I h.ultra.1 h.ultra.2.1 u ⟨g,c,rfl⟩).mpr hx

include h in
theorem fine_identity (d : Nu_rep_m I S) (id : Nu_identity_d Z d) (y : (Q).Domain) :
    (Q).mem y (q d) ↔ ∃ x, M.mem x T ∧ Im x y := by
  refine Quotient.inductionOn y (fun f => ?_)
  constructor
  · rintro ⟨B,hb,point⟩
    have reg (i : M.Domain) (ib : M.mem i B) : ∃ x, M.mem x i ∧ M.PairMember I i x f.graph := by
      obtain ⟨x,z,r,s,xz⟩ := point i ib
      have eq := d.function.2 _ _ _ s (id _ (h.ultra.1.1 _ hb _ ib))
      exact ⟨x,eq ▸ xz,r⟩
    obtain ⟨x,hx,hf⟩ := h.press_down C hb reg
    exact ⟨x,hx,fiber_image (C := C) h hf⟩
  · rintro ⟨x,hx,u⟩
    obtain ⟨B,hb,cone⟩ := h.fine _ hx
    obtain ⟨g,c,eq⟩ := u
    rw [← eq]
    exact (nu_class_member_l I h.ultra.1 _ _).mpr
      ⟨B,hb,fun i hi => ⟨x,i,c i (h.ultra.1.1 _ hb _ hi),id i (h.ultra.1.1 _ hb _ hi),
        ((cone i).mp hi).2⟩⟩

include h in
/-- Retain the exact constant representatives of the chosen fine seed,
so comparisons with the bounded ground realization use the same map. -/
theorem FineSeedWithImages : ∃ j s, Seed C L δ T j s ∧ ∀ x, Im x (j x) := by
  obtain ⟨j,im⟩ := Classical.axiomOfChoice (nu_image_total_l I h.ultra.1 Z)
  have el : Elementary M Q j := by
    intro n φ fc ρ τ ij
    exact nu_project_elementary_l C h.ultra φ fc ρ τ (fun i => by rw [ij]; exact im _)
  obtain ⟨d,id⟩ := nu_identity_exists_l Z S
  let s : (Q).Domain := q d
  have ss : (Q).mem s (j S) := by
    obtain ⟨g,c,e⟩ := im S
    change nu_member_d I h.ultra.1 (q d) (j S)
    rw [← e]
    exact (nu_class_member_l I h.ultra.1 d g).mpr
      ⟨S,h.ultra.1.2.1,fun i hi => ⟨i,S,id i hi,c i hi,hi⟩⟩
  have convert (x : M.Domain) (y : (Q).Domain) : Im x y ↔ j x = y :=
    ⟨fun u => (nu_image_eq_l I h.ultra.1 h.ultra.2.1 (im x) u).mpr rfl,
     by rintro rfl; exact im _⟩
  refine ⟨j,s,⟨el,?_,?_,?_,?_⟩,im⟩
  · intro y
    exact (fine_identity (C := C) h d id y).trans
      (exists_congr fun x => and_congr Iff.rfl (convert x y))
  · exact el.size (ZF.modelsKP Z) (ZF.modelsKP (ZFC.models_zf_l L))
      (fun x hx => ((h.space x).mp hx).2) _ ss
  · intro a
    obtain ⟨t,sub,ht⟩ := nu_trace_l C h.ultra T a
    exact ⟨t,sub,fun x xt => ht x (j x) xt (im x)⟩
  · intro X sm y
    exact (small_image (C := C) h sm (im _) y).trans
      (exists_congr fun x => and_congr Iff.rfl (convert x y))

include h in
theorem FineSeed : ∃ j s, Seed C L δ T j s := by
  obtain ⟨j,s,seed,_⟩ := FineSeedWithImages (C := C) h
  exact ⟨j,s,seed⟩
end

/-- Internal supercompactness suffices to construct an actual ZFC
ultrapower and its small seed over every prescribed ground set. -/
theorem supercompact_seed (C' : M.Models ZFC)
    (sc : Intro.SupercompactAt (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C'))) δ)
    (T : M.Domain) :
    ∃ N : Structure.{u}, ∃ CN : N.Models ZFC, ∃ j s, Seed C' CN δ T j s := by
  obtain ⟨S,U,h⟩ := supercompact_measure_exists C' sc T
  exact ⟨_,_,FineSeed (C := C') h⟩

end UltimateL.CaptureModel
