import UltimateL_WoodinSteelNamedSharpDiagram
/-! A genuine distinguished set is retained in the blueprint's Skolem system,
truth tasks, and interpretation. This compiles the real slices of its supported
terms; no Wadge reduction of those slices to the blueprint is an input. -/
namespace UltimateL.Intro.RankMarker.SteelCaseTwo
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_option maxHeartbeats 3200000 in
theorem named_indiscernible_diagram {w κ c X L R C H J D Cw Sw T Dw G Cf P S B Tf U Ff : M.Domain}
    (real : Baire_d I w R) (ok : M.IsOrdinal κ) (src : Smem_d I c X L)
    (tr : M.TransitiveSet X) (ord : M.MemberSubset κ X) (rr : M.MemberSubset R X) (cx : M.mem C X)
    (weak : Wsk_d I w c X C Cw Sw T Dw G)
    (family : Mc_family_d K w κ c X R C Cf P S B Tf J U Ff)
    (bp : Bp_set_d I w c X R C H J D) (ind : Mc_indiscernible_d I w c X R C H) :
    ∃ V F o one Y, V_d I w V ∧ M.IsSetInjectionFromTo I F V w ∧ Num_d 0 o ∧ Num_d 1 one ∧
      (∀ y, M.mem y Y ↔ M.mem y R ∧ SharpRow Z w R o one F D y) ∧ ∀ {A}, M.mem A X → ∀ (t : Bp_term_m I w R κ T),
      Bp_supported_d I H t → Wt_eval_d I G bp_seed_l (St_realize_m I t) A →
      Reduces (M:=M) w R A Y := by
  obtain ⟨o,empty,ow⟩ := real.1.1.1
  obtain ⟨one,h₁⟩ := num_exists_l K 1
  have lim : M.IsLimitOrdinal w := ⟨real.1.isOrdinal K,⟨o,ow⟩,fun k kw => by
    obtain ⟨l,kl,lw⟩ := real.1.1.2 k kw
    exact ⟨l,lw,kl.predecessor_mem⟩⟩
  obtain ⟨V,rank⟩ := ZF.v_exists_l I Z lim.1
  obtain ⟨F,num⟩ := ZFC.v_omega_countable_l CM real.1 rank
  obtain ⟨Y,read⟩ := sharp_diagram_exists Z w R o one F D
  refine ⟨V,F,o,one,Y,rank,num,empty,h₁,read,?_⟩
  intro A ax t support value
  obtain ⟨a,n,r,nw,query⟩ := bp_real_member_query_l Z real.1 ok src.1 ord rr cx weak
    (smem_ext_l I src.1 src.2 tr Z.1) family bp ind t support value
  obtainₛ x,id := ⟪idₛ(w)⟫ using I
  obtain ⟨p0,j0,_,⟨hdr,ac,jc⟩,jJ,_⟩ := query x ((real.2 x).mpr id.1.1)
  obtain ⟨hdr',hc,_,_,hp⟩ := (family.domain j0).mp jJ
  obtain ⟨a',ac',_,_,ap⟩ := (family.labels hdr').mp hc
  obtain rfl : hdr = hdr' := (kpair_injective_l M jc hp).1
  obtain rfl : a = a' := (kpair_injective_l M ac ap).1
  obtain ⟨_,_,_,form⟩ := (family.codes a).mp ac'
  have hV := ZF.v_kpair_mem_l Z lim rank (sformula_finite_rank_l Z real.1 rank form)
    (ZF.v_ordinal_mem_l I Z rank nw) ac
  obtain ⟨k,kw,hk⟩ := num.1.2.2 hdr hV
  obtain ⟨h,hf,hl⟩ := ZF.exists_constantFunction Z I (source:=w) kw
  apply encoded_row Z real empty h₁ num hk ((real.2 h).mpr hf) ((hl o k).mpr ⟨ow,rfl⟩) read (xs:=r)
  intro x xr
  obtain ⟨q,j,rows,⟨c',ac',jc'⟩,_,truth⟩ := query x xr
  obtain rfl : hdr=c' := kpair_unique_l M Z.1 ac ac'
  exact ⟨q,j,rows,jc',truth.trans ((src.2 x A).trans ((and_iff_right (rr x xr)).trans (and_iff_right ax)))⟩

#print axioms named_indiscernible_diagram
end UltimateL.Intro.RankMarker.SteelCaseTwo
