import UltimateL_CommonOuter
import UltimateL_WoodinTailDensity
import UltimateL_WoodinWeakCollapseTrees

/-! Absorb a generic for an arbitrary small poset in the lower stage
into a genuinely checked whole interval, fixing every lower object. -/
namespace UltimateL.Intro.WeakCollapse.OrdinaryTailProof
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Sealing.Levy
universe u v k
theorem iso_to_full {M : Structure.{u}} {N : Structure.{v}} {A : Sort k}
    {l : A → M.Domain → Prop} {r : A → N.Domain → Prop} (h : Miso_over_d M N l r) :
    ∃ e : FullMap M N, ∀ x a, l x a ↔ r x (e.map a) := by
  obtain ⟨f,mem,inj,onto,fix⟩ := h
  refine ⟨⟨f,inj,fun a y => ?_⟩,fix⟩
  obtain ⟨b,rfl⟩ := onto y
  exact (mem b a).symm.trans ⟨fun h => ⟨b,h,rfl⟩,fun ⟨c,hc,eq⟩ => inj eq ▸ hc⟩

variable {M : Structure.{u}} (C : M.Models ZFC) {N : Structure.{v}} (CN : N.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "ZN" => ZFC.models_zf_l CN
local_alias "J" => kp_pair_l (ZF.modelsKP ZN)
variable (j : FullMap M N)
variable {w α κ β Ka Pa Ua Kb Pb Ub : M.Domain} {D R : N.Domain} {H : N.Domain → Prop}
    (O : Cond_order_d N D R D) (small : Generic_d N D R D H)
local_alias "Cut" => extension_l N ZN D R D H

include O small in
/-- No top condition in the small poset is assumed. The canonical
finite-sequence collapse absorbs its actual generic; the checked dense
graph has the genuine ordinary interval as its entire target. -/
theorem small_into_whole_interval (base : Levy Z w α Ka Pa Ua) (high : Levy Z w β Kb Pb Ub)
    (hw : M.IsOmega w) (ob : M.IsOrdinal β) (card : M.IsUncountableCardinal I w κ)
    (succ : M.SuccessorOf β κ) (ak : M.MemberSubset α κ)
    (nc : N.IsUncountableCardinal J (j.map w) (j.map κ)) (size : N.CardinalLessOrEqual J D (j.map κ))
    (count : ∃ enum : Nat → N.Domain, Function.Surjective enum) :
    ∃ B S, OrdinaryTail Ka Pb B S ∧
      ∃ G : N.Domain → Prop, Generic_d N (j.map B) (j.map S) (j.map B) G ∧
        ∃ f : FullMap Cut (extension_l N ZN (j.map B) (j.map S) (j.map B) G),
          ∀ x y, Gval_d N D R D H x y → Gval_d N (j.map B) (j.map S) (j.map B) G x (f.map y) := by
  obtain ⟨K,P,U,middle⟩ := levy_exists Z w κ
  obtain ⟨Bm,Sm,mid⟩ := ordinary_tail_exists C Ka P
  obtain ⟨Br,Sr,row⟩ := ordinary_tail_exists C K Pb
  obtain ⟨B,S,full⟩ := ordinary_tail_exists C Ka Pb
  obtain ⟨A,T,space,seq,ord⟩ := fseq_collapse_order_l Z hw κ
  have hwN := image_omega_kp_l j.map j.inj j.full Z (ZF.modelsKP ZN) hw
  have seqN := image_cond_order_l (ZF.modelsKP Z) ZN.1 j.map j.inj j.full seq
  have fs := image_fseq_l Z ZN j.map j.inj j.full hw hwN space
  have entry := image_entry_iff_l j.map j.inj j.full (KP.exists_pair (ZF.modelsKP Z)) ZN.1
  have ordN (s t : N.Domain) : Entry_d N s t (j.map T) ↔
      N.mem s (j.map A) ∧ N.mem t (j.map A) ∧ N.MemberSubset t s := by
    constructor
    · intro st
      obtain ⟨s,t,old,rfl,rfl⟩ := image_entry_pull_l (ZF.modelsKP Z) ZN.1 j.map j.inj j.full st
      obtain ⟨hs,ht,sub⟩ := (ord s t).mp old
      exact ⟨j.mem.mpr hs,j.mem.mpr ht,(image_subset_iff_l j.map j.inj j.full).mpr sub⟩
    · rintro ⟨hs,ht,sub⟩
      obtain ⟨s,hs₀,rfl⟩ := (j.full A s).mp hs
      obtain ⟨t,ht₀,rfl⟩ := (j.full A t).mp ht
      exact (entry s t T).mp ((ord s t).mpr ⟨hs₀,ht₀,(image_subset_iff_l j.map j.inj j.full).mp sub⟩)
  obtain ⟨G,g,k,gr⟩ := extension_embeds_in_collapse CN count O small hwN nc size fs seqN ordN
  obtain ⟨F,d⟩ := ordinary_whole_tail_dense C base middle high mid row full hw ob card succ ak space seq ord
  have dense := checked_dense C ZN j d
  have tailOrder := image_cond_order_l (ZF.modelsKP Z) ZN.1 j.map j.inj j.full (full.poset C)
  obtain ⟨t,ht,top⟩ := middle_top C hw high full
  have topN q (hq : N.mem q (j.map B)) : Entry_d N q (j.map t) (j.map S) := by
    obtain ⟨q,hq₀,rfl⟩ := (j.full B q).mp hq
    exact (entry q t S).mp (top q hq₀)
  obtain ⟨gW,iso⟩ := dense.push_extension_l ZN seqN tailOrder (j.mem.mpr ht) topN g
  obtain ⟨a,ov⟩ := iso_to_full iso
  exact ⟨B,S,full,_,gW,k.composed a,fun x y yv => (ov x _).mp (gr x y yv)⟩

end UltimateL.Intro.WeakCollapse.OrdinaryTailProof
