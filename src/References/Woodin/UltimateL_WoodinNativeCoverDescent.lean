import UltimateL_WoodinWilsonBoundedPair
import YesMetaZFC.SetTheory.Card.BoundedComparison

/-! Descent of the same absolute-pair certificate into a seed's native
rank quotient. The negative forcing condition argument is from the
repository's SteelPull; a set-range realization now replaces its
external well-foundedness assumption. -/
namespace UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Maximality
universe u v
variable {N : Structure.{u}} {D : Structure.{v}}
    (C : N.Models ZFC) (CD : D.Models ZFC) (i : FullMap N D)
    (count : ∃ f : Nat → D.Domain, Function.Surjective f)
local_alias "Z" => ZFC.models_zf_l C
local_alias "ZD" => ZFC.models_zf_l CD
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "J" => kp_pair_l (ZF.modelsKP ZD)
include count CD in
/-- Transfer the actual forced cover at one native poset, without
postulating external well-foundedness or that every native generic
has a compatible ambient generic. -/
theorem force_cover_down_set_range {V : D.Domain}
    (range : ∀ y, D.mem y V ↔ ∃ x, i.map x = y) {w P Q H Y F T S : N.Domain}
    (hw : N.IsOmega w) (ord : Cond_order_d N P Q P)
    (prod : N.IsCartesianProduct I Y w H) (words : Fseq_space_d I w Y F)
    (pos : Tree_d (M := N) F T) (neg : Tree_d (M := N) F S)
    (outside : Cr_force_cover_d (M := D) (i.map P) (i.map Q) (i.map w)
      (i.map Y) (i.map F) (i.map T) (i.map S)) :
    Cr_force_cover_d (M := N) P Q w Y F T S := by
  obtain ⟨enum,onto⟩ := count
  have O := image_cond_order_l (ZF.modelsKP Z) ZD.1 i.map i.inj i.full ord
  intro b hb ne
  let a : Fin 5 → N.Domain := fun l => [w,Y,F,T,S].get l
  obtain ⟨τ,check⟩ := Classical.axiomOfChoice (fun l : Fin 5 =>
    (zf_check_l N Z hb (a l)).imp fun _ h => h.1)
  let ξ : Env N 5 := ⟨τ,fun _ => b⟩
  refine ⟨τ,check,Classical.byContradiction fun no => ?_⟩
  have names l : Name_d N P (τ l) := check_name_l N (check_range_l N Z) hb (check l)
  obtain ⟨q,hq,qn⟩ := regular_neg_witness_l
    (forces_closed_regular_l ord Z cr_tree_total_m cr_tree_total_m_freeClosed ξ names) hb ne no
  obtain ⟨G,g,gq⟩ := internal_generic_l O enum onto (i.mem.mpr hq.1)
    (fun eq => hq.2.1 (i.inj eq))
  have h := g.ground_pull_l (ZF.modelsKP Z) ZD.1 i.map i.inj i.full
  let E := extension_l D ZD (i.map P) (i.map Q) (i.map P) G
  let ZE := preserves_zf_l O ZD g
  let L := extension_l N Z P Q P (G ∘ i.map)
  let CL := preserves_zfc_l ord C h
  let ZL := ZFC.models_zf_l CL
  obtain ⟨e,ck,fe,ei⟩ := check_map_l O ZD g gq
  have eg x := (gval_check_map_l O ZD g gq e ck x (e x)).mpr rfl
  have gb : (G ∘ i.map) b := h.upward q b gq hb hq.2.2
  obtain ⟨k,kc,kf,ki⟩ := check_map_l ord Z h gb
  have kg t := (gval_check_map_l ord Z h gb k kc t (k t)).mpr rfl
  obtain ⟨j,comm,_⟩ := common_lift_of_set_range Z ZD i ord g range k kg e eg
  have same t : j.map (k t) = e (i.map t) := comm t
  have cov := outside.truth_l CD O g e eg
  have transferred : Cr_tree_total_d ZE
      (fun l => [j.map (k w),j.map (k Y),j.map (k F),j.map (k T),j.map (k S)].get l) := by
    have eq : (fun l : Fin 5 => [j.map (k w),j.map (k Y),j.map (k F),j.map (k T),j.map (k S)].get l) =
        (fun l => [e (i.map w),e (i.map Y),e (i.map F),e (i.map T),e (i.map S)].get l) :=
      funext (Fin.cases (same w) (Fin.cases (same Y) (Fin.cases (same F)
        (Fin.cases (same T) (Fin.cases (same S) (fun l => l.elim0))))))
    rw [eq]
    exact cov
  have omega := image_omega_kp_l k ki kf Z (ZF.modelsKP ZL) hw
  have down := transferred.reflect_l CL ZE j.map j.inj j.full omega
    (image_omega_kp_l j.map j.inj j.full ZL (ZF.modelsKP ZE) omega)
    (image_product_l k ki kf prod) (image_fseq_l Z ZL k ki kf hw omega words)
    (image_tree_l k ki kf pos) (image_tree_l k ki kf neg)
  let η : Env L 5 := ⟨fun l => k (a l),fun _ => k b⟩
  have val l : Qval_d N P Q P (G ∘ i.map) (τ l) (η.bound l) := kc _ _ (check l)
  have eq : η.bound = (fun l => [k w,k Y,k F,k T,k S].get l) :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (Fin.cases rfl (fun l => l.elim0))))))
  have sat := (cr_tree_total_sat_l ZL η).mpr (eq.symm ▸ down)
  exact (Formula.satisfies_neg_iff η cr_tree_total_m).mp
    ((forcing_closed_truth_l Z ord h (.neg cr_tree_total_m) cr_tree_total_m_freeClosed ξ η val).mp
      ⟨q,gq,(forces_neg_l Z.1 cr_tree_total_m ξ q).mpr qn⟩) sat


include count CD in
/-- Simultaneous transfer of the universal small-poset bound: inner
smallness is converted to a definite smaller ordinal; it therefore
stays small in the ambient model provided the bounding ordinal is an
ambient cardinal. No agreement on arbitrary powersets is needed. -/
theorem wilson_cover_down_set_range {V : D.Domain} (range : ∀ y, D.mem y V ↔ ∃ x, i.map x = y)
    {δ w H Y F T S : N.Domain} (ordδ : N.IsOrdinal δ) (card : D.IsCardinal J (i.map δ))
    (hw : N.IsOmega w) (prod : N.IsCartesianProduct I Y w H) (words : Fseq_space_d I w Y F)
    (pos : Tree_d F T) (neg : Tree_d F S)
    (outside : WilsonCoverBelow J (i.map δ) (i.map w) (i.map Y) (i.map F) (i.map T) (i.map S)) :
    WilsonCoverBelow I δ w Y F T S := by
  intro P U small O
  obtain ⟨μ,md,le⟩ := ZF.ordinal_small_bound_l I Z ordδ small
  obtain ⟨b,inj⟩ := le
  have in' := image_injection_l (hEN:=ZD.1) (hPN:=KP.exists_pair (ZF.modelsKP ZD)) i.map i.inj i.full inj
  have μd := i.mem.mpr md
  obtain ⟨c,inc⟩ := ZF.exists_inclusionInjection ZD J (card.1.transitive.memberSubset μd)
  have small' : D.CardinalLess J (i.map P) (i.map δ) :=
    ⟨ZF.exists_compositionInjection ZD J in' inc, fun eq => by
      obtain ⟨_,back⟩ := eq.symm ZD J
      exact ZF.cardinal_not_le_member_l J ZD card μd (ZF.exists_compositionInjection ZD J back.1 in')⟩
  exact force_cover_down_set_range C CD i count range hw O prod words pos neg
    (outside _ _ small' (image_cond_order_l (ZF.modelsKP Z) ZD.1 i.map i.inj i.full O))



include count CD in
/-- Descend a bounded-stage pair and its *whole* small-forcing
certificate into a full set-range rank. The pointset and the space
of reals do not need to be in range: their native trace is constructed
by separation in the smaller model. -/
theorem native_wilson_pair_of_image_fields {V : D.Domain}
    (range : ∀ y, D.mem y V ↔ ∃ x, i.map x = y)
    {δ w H Y F T S : N.Domain} (ordδ : N.IsOrdinal δ) (card : D.IsCardinal J (i.map δ)) (hw : N.IsOmega w)
    {R X : D.Domain} (ground : GroundPair ZD (i.map w) R X (i.map H) (i.map Y) (i.map F) (i.map T) (i.map S))
    (outside : WilsonCoverBelow J (i.map δ) (i.map w) (i.map Y) (i.map F) (i.map T) (i.map S)) :
    ∃ R₀ X₀, GroundPair Z w R₀ X₀ H Y F T S ∧
      (∀ x, Fn0_d w w x → (N.mem x X₀ ↔ D.mem (i.map x) X)) ∧ WilsonCoverBelow I δ w Y F T S := by
  obtain ⟨real,qp,fp,tr,ts,signs⟩ := ground
  obtain ⟨q,prod⟩ := ZF.exists_cartesianProduct Z I w H
  have q' := image_product_l (hEN:=ZD.1) (hPN:=KP.exists_pair (ZF.modelsKP ZD)) i.map i.inj i.full prod
  have eq := i.inj (ZD.1.eq_of_same_members _ _ (fun x => (q' x).trans (qp x).symm))
  subst q
  obtain ⟨f,words⟩ := ZF.fseq_space_exists_l I Z hw Y
  have f' := image_fseq_l Z ZD i.map i.inj i.full hw real.1 words
  have ef := i.inj (ZD.1.eq_of_same_members _ _ (fun x => (f' x).trans (fp x).symm))
  subst f
  have tree {B : N.Domain} (big : Tree_d (i.map F) (i.map B)) : Tree_d F B :=
    ⟨(image_subset_iff_l i.map i.inj i.full).mp big.1,
      fun a ha b hb sub => i.mem.mp (big.2 _ (i.mem.mpr ha) _ (i.mem.mpr hb)
        ((image_subset_iff_l i.map i.inj i.full).mpr sub))⟩
  obtain ⟨R₀,X₀,gp,read⟩ := ground_trace_of_signed_images C ZD i hw prod words (tree tr) (tree ts) signs
  exact ⟨R₀,X₀,gp,read,wilson_cover_down_set_range C CD i count range ordδ card hw prod words (tree tr) (tree ts) outside⟩

#print axioms native_wilson_pair_of_image_fields
end UltimateL.Intro.WeakCollapse.OrdinaryMeasures
