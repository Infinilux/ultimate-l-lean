import UltimateL_WoodinIssue30SpliceStar
/-!
# Absorb a prescribed small filter into an ordinary collapse prefix

The original small order has a top here. One common finite-sequence
collapse converts both sides to ordinary prefixes ending in the same
coordinate. No regularity of the full height occurs in this argument.
-/
namespace UltimateL.Intro.WeakCollapse.Steel66
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
open Steel67 FiniteShell Relative ProductLevy
namespace SmallStep
open OrdinaryTailProof
variable {M : Structure.{0}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
open Symmetric
variable {w κ α Ω A P R K Q S B V X T b : M.Domain}
  {g : M.Domain → Prop}
local_alias "L" => extension_l M Z X T X g


theorem prefix_dense (hw : M.IsOmega w) (card : M.IsUncountableCardinal I w κ)
    (oa : M.IsOrdinal α) (succ : M.SuccessorOf α κ)
    (low : Levy Z w α A P R) (sp : Fseq_space_d I w κ B)
    (seq : Cond_order_d M B V B)
    (law : ∀ r s, Entry_d M r s V ↔ M.mem r B ∧ M.mem s B ∧ M.MemberSubset s r) :
    ∃ F, Dmap_d B V B P R P F := by
  obtain ⟨o,empty⟩ := KP.exists_empty k
  obtain ⟨K₀,P₀,U₀,base⟩ := levy_exists Z w o
  obtain ⟨K,Q,S,mid⟩ := levy_exists Z w κ
  obtain ⟨B₀,S₀,first⟩ := ordinary_tail_exists C K₀ Q
  obtain ⟨B₁,S₁,last⟩ := ordinary_tail_exists C K P
  have tail : OrdinaryTail (M:=M) K₀ P P R := by
    refine ⟨fun p => ⟨fun hp => ⟨hp,?_⟩,And.left⟩,low.order⟩
    rintro a _ ⟨x,hx,_⟩
    obtain ⟨u,hu,_⟩ := (base.positions x).mp hx
    exact empty u hu
  exact ordinary_whole_tail_dense C base mid low first last tail hw oa card succ
    (fun a h => (empty a h).elim) sp seq law

variable {N : Structure.{0}} (W : N.Models ZF) (q : FullMap M N)

theorem push_both {F : M.Domain} (hw : M.IsOmega w)
    (low : Levy Z w α A P R) (seq : Cond_order_d M B V B)
    (law : ∀ r s, Entry_d M r s V ↔ M.mem r B ∧ M.mem s B ∧ M.MemberSubset s r)
    (d : Dmap_d B V B P R P F)
    {h : M.Domain → Prop} {t : N.Domain → Prop}
    (gen : Generic_d M B V B h) (gen' : Generic_d N (q.map B) (q.map V) (q.map B) t)
    (iso : SameExtension Z W (unitMap M) q B V h t) :
    ∃ f g, Generic_d M P R P f ∧ Generic_d N (q.map P) (q.map R) (q.map P) g ∧
      SameExtension Z W (unitMap M) q P R f g := by
  have low' := levy_image Z W q hw low
  have d' := checked_graph (C:=C) W q d law (order_image Z W q law)
  have seq' := image_cond_order_l k W.1 q.map q.inj q.full seq
  obtain ⟨u,hu,top⟩ := Levy.top Z hw low
  obtain ⟨v,hv,top'⟩ := Levy.top W (image_omega_kp_l q.map q.inj q.full Z
    (ZF.modelsKP W) hw) low'
  obtain ⟨one,eq⟩ := d.push_extension_l Z seq (Levy.poset Z low) hu top gen
  obtain ⟨two,eq'⟩ := d'.push_extension_l W seq' (Levy.poset W low') hv top' gen'
  exact ⟨_,_,one,two,eq.symm_l.trans_l ((Miso_over_d.trans_l iso (eq'.comp_l q.map)))⟩

variable (O : Cond_order_d M X T X) (gen : Generic_d M X T X g)
   (j : FullMap M L) (own : ∀ x, Gval_d M X T X g x (j.map x))
local_alias "W₀" => preserves_zf_l O Z gen

include own in
set_option maxHeartbeats 1800000 in
theorem common_front (hw : M.IsOmega w) (card : M.IsUncountableCardinal I w κ)
    (oa : M.IsOrdinal α) (succ : M.SuccessorOf α κ)
    (low : Levy Z w α A P R)
    (size : M.CardinalLessOrEqual I X κ) (gb : g b)
    (top : ∀ x, M.mem x X → Entry_d M x b T)
    (count : ∃ e : Nat → M.Domain, Function.Surjective e) :
    ∃ f t, Generic_d M P R P f ∧ Generic_d L (j.map P) (j.map R) (j.map P) t ∧
      SameExtension Z W₀ (unitMap M) j P R f t := by
  obtain ⟨B,V,sp,seq,law⟩ := fseq_collapse_order_l Z hw κ
  obtain ⟨F,d⟩ := prefix_dense C hw card oa succ low sp seq law
  obtain ⟨e,onto⟩ := count
  obtain ⟨u,all⟩ := extension_countable_l Z (B:=X) (R:=T) (z:=X) (G:=g) e onto
  have seq' := image_cond_order_l k W₀.1 j.map j.inj j.full seq
  obtain ⟨a,ha,_⟩ := Levy.top Z hw low
  obtain ⟨r,y,hr,_⟩ := d.dense a ha (fun eq => KP.mem_irrefl_d k P (eq ▸ ha))
  have pos := (d.domain _ _ hr).1.1
  obtain ⟨t,gt,_⟩ := internal_generic_l seq' u all (j.mem.mpr pos)
    (fun eq => KP.mem_irrefl_d k B (j.inj eq ▸ pos))
  obtain ⟨i,check,_,_⟩ := check_map_l O Z gen gb
  have same : i = j.map := funext fun z => (gval_check_map_l O Z gen gb i check z _).mp (own z)
  subst i
  obtain ⟨h,gh,iso⟩ := fseq_pair_absorption_l C O seq hw card size sp law top gen gb
    j.map check (fun _ _ _ _ => Iff.rfl) seq' gt
  exact push_both C W₀ j hw low seq law d gh gt iso

include own in
theorem absorb_top (hw : M.IsOmega w) (card : M.IsUncountableCardinal I w κ)
    (ord : M.IsOrdinal Ω) (aΩ : M.mem α Ω) (succ : M.SuccessorOf α κ)
    (high : Levy Z w Ω K Q S)
    (size : M.CardinalLessOrEqual I X κ) (gb : g b)
    (top : ∀ x, M.mem x X → Entry_d M x b T)
    (cof : CofinalCardinals C Ω) (count : ∃ e : Nat → M.Domain, Function.Surjective e) :
    ∃ H G, Generic_d M Q S Q H ∧ Generic_d L (j.map Q) (j.map S) (j.map Q) G ∧
      Matched C (preserves_zfc_l O C gen) (unitMap M) j w Ω Q S H G := by
  obtain ⟨A,P,R,low⟩ := levy_exists Z w α
  obtain ⟨f,t,gf,gt,iso⟩ :=
    common_front C O gen j own hw card (ord.mem aΩ) succ low size gb top count
  exact splice_star C C (preserves_zfc_l O C gen) (unitMap M) j hw ord aΩ low high gf gt iso cof count

#print axioms prefix_dense
#print axioms push_both
#print axioms common_front
#print axioms absorb_top
end SmallStep
end UltimateL.Intro.WeakCollapse.Steel66
