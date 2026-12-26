import UltimateL_WoodinSmallTail
import UltimateL_WoodinDerivedHCUnion
namespace UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.WeakCollapse.OrdinaryTailProof
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

private theorem countable_dense {P R Q U F X w} (O : Cond_order_d M P R P)
    (L : Cond_order_d M Q U Q) (d : Dmap_d P R P Q U Q F)
    (before : ∀ {G : M.Domain → Prop} (g : Generic_d M P R P G)
      (i : FullMap M (extension_l M Z P R P G)), (∀ a, Gval_d M P R P G a (i.map a)) →
      (extension_l M Z P R P G).CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (preserves_zf_l O Z g)))
        (i.map X) (i.map w))
    {H : M.Domain → Prop} (h : Generic_d M Q U Q H) (e : FullMap M (extension_l M Z Q U Q H))
    (eg : ∀ a, Gval_d M Q U Q H a (e.map a)) :
    (extension_l M Z Q U Q H).CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (preserves_zf_l L Z h)))
      (e.map X) (e.map w) := by
  obtain ⟨p,hp⟩ := h.inhabited
  have r := d.regular_l L
  have g := reg_generic_l O L Z r h (r.dense_hit_l Z L h hp (fun q hq => d.dense q hq.1 hq.2.1))
  obtain ⟨b,bg⟩:=g.inhabited
  obtain ⟨k,ck,kf,ki⟩:=check_map_l O Z g bg
  let i:FullMap M _ := ⟨k,ki,kf⟩
  have ig a: Gval_d M P R P _ a (i.map a):=(gval_check_map_l O Z g bg k ck a (k a)).mpr rfl
  obtain ⟨f,over⟩ := iso_to_full (d.ground_l Z O L h)
  have commute a : f.map (i.map a) = e.map a := ((over a _).mp (ig a)).unique_l L Z h (eg a)
  obtain ⟨k,hk⟩ := before g i ig
  have W := preserves_zf_l L Z h
  have mapped := image_injection_l (hEN:=W.1) (hPN:=KP.exists_pair (ZF.modelsKP W))
    f.map f.inj f.full hk
  exact ⟨f.map k,by simpa only [kp_pair_l,commute] using mapped⟩

/-- The check of any nonempty ordinal κ is countable on the *actual*
κ-row at height κ+1; no regularity or cardinal assumption on κ. -/
theorem ordinary_last_coordinate_countable_zhu {w κ β K P U : M.Domain}
    (high : Levy Z w β K P U) (hw : M.IsOmega w) (ob : M.IsOrdinal β)
    (succ : M.SuccessorOf β κ) (inh : ∃ t, M.mem t κ)
    {G : M.Domain → Prop} (g : Generic_d M P U P G) (e : FullMap M (extension_l M Z P U P G))
    (eg : ∀ a, Gval_d M P U P G a (e.map a)) :
    (extension_l M Z P U P G).CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (preserves_zf_l (Levy.poset Z high) Z g)))
      (e.map κ) (e.map w) := by
  obtain ⟨K₀,P₀,U₀,low⟩ := levy_exists Z w κ
  obtain ⟨B,S,tail⟩ := ordinary_tail_exists C K₀ P
  obtain ⟨A,T,space,seq,ord⟩ := fseq_collapse_order_l Z hw κ
  obtain ⟨F,tag,_⟩ := ordinary_last_row_dense C low high tail hw ob succ inh space ord
  have ok := ob.mem succ.predecessor_mem
  have incl := ob.transitive.memberSubset succ.predecessor_mem
  obtain ⟨J,V,F₁,prod,O₁,join,_,_⟩ := ordinary_tail_factor C low high tail ok incl hw
  obtain ⟨J₀,V₀,small,O₀⟩ := product_order_l Z (Levy.poset Z low) seq
  obtain ⟨F₂,right⟩ := product_map_right C (Levy.poset Z low) small prod tag
  refine countable_dense C O₁ (Levy.poset Z high) join ?_ g e eg
  intro H h i ig
  refine countable_dense C O₀ O₁ right ?_ h i ig
  intro H' h' j jg
  obtain ⟨b,hb,top⟩ := Levy.top Z hw low
  obtain ⟨r,fn,onto⟩ := small.right_surjection_l Z (Levy.poset Z low) seq O₀ hb top
    (fseq_psurj_l Z hw space ord inh) h' j.map jg
  have W := preserves_zf_l O₀ Z h'
  have num := image_omega_kp_l j.map j.inj j.full Z (ZF.modelsKP W) hw
  obtain ⟨k,hk,_⟩ := ZF.exists_rightInverseInjection_of_surjection_from_ordinal W
    (kp_pair_l (ZF.modelsKP W)) (num.isOrdinal (ZF.modelsKP W)) fn onto
  exact ⟨k,hk⟩


#print axioms ordinary_last_coordinate_countable_zhu
end UltimateL.Intro.WeakCollapse.OrdinaryMeasures
