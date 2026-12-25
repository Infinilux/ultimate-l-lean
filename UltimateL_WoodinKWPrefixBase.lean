import UltimateL_WoodinKWPrefixForcing

/-! Non-emptiness of the auxiliary forcing, and the fact that inclusion
of a prefix generic in a full generic is already exact restriction. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open UltimateL.Intro UltimateL.Sealing YesMetaZFC.Model.Forcing.Internal
open Internal FilterZF
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 680000
open LargeCardinal Pmax

variable {N : Structure.{0}} (C : N.Models ZFC)
local_alias "W" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP W)
variable (e : FullMap N M) {w Ω : M.Domain} (small : GhKWSmallPowers Z w Ω)

open UltimateL.Intro.WeakCollapse.OrdinaryTailProof
open UltimateL.Sealing.Levy UltimateL.Sealing.Levy.CheckedRows

include C in
theorem gh_kw_exact_prefix {v α K₀ Q T δ K₁ P S : N.Domain} {U G : N.Domain → Prop}
    (hw : N.IsOmega v) (low : Levy W v α K₀ Q T) (hi : Levy W v δ K₁ P S)
    (od : N.IsOrdinal δ) (ad : N.mem α δ)
    (gu : Generic_d N Q T Q U) (gg : Generic_d N P S P G) (inc : ∀ p,U p → G p) :
    U = fun p => N.mem p Q ∧ G p := by
  obtain ⟨f,emb,edge⟩ := initial_embedding C low hi (od.mem ad) (od.transitive α ad) hw
  funext p
  apply propext
  refine ⟨fun up => ⟨(gu.proper p up).1,inc p up⟩,?_⟩
  rintro ⟨pq,gp⟩
  apply (gu.mem_iff_compatible_l W (Levy.poset W low) pq).mpr
  intro q uq
  apply (emb.compat q p q p ((edge q q).mpr ⟨(gu.proper q uq).1,rfl⟩)
    ((edge p p).mpr ⟨pq,rfl⟩)).mp
  exact (gg.mem_iff_compatible_l W (Levy.poset W hi) (gg.proper p gp).1).mp gp q (inc q uq)

include small
theorem gh_kw_prefix_nonempty {v : N.Domain} {B O : M.Domain} (hw : N.IsOmega v)
    (frame : GhKWPrefixOrder C e Ω v B O) : ∃ F,M.mem F B := by
  have low : M.mem (e.map v) Ω := by
    rw [(image_omega_kp_l e.map e.inj e.full W K hw).eq_l Z.1 small.nat]
    exact (small.one.2 w (small.nat.isOrdinal K)).mpr (ZF.exists_inclusionInjection Z J (fun _ h => h))
  obtain ⟨Q₀,Q,T,levy⟩ := levy_exists W v v
  obtain ⟨μ,cm,vm,_,mt⟩ := gh_kw_power_step Z C e small hw low low
  obtain ⟨_,inj⟩ := gh_kw_levy_bound C hw levy cm (cm.1.1.transitive v vm)
  obtain ⟨_,cnt⟩ := (small.one.2 _ (small.one.1.mem mt)).mp mt
  have size := ZF.exists_compositionInjection Z J (image_injection_l e.map e.inj e.full inj) cnt
  have L := Levy.poset W levy
  obtain ⟨b,hb,_⟩ := Levy.top W hw levy
  obtain ⟨F,_,sub,g⟩ := gh_kw_full_generic Z C e small L size hb
  obtain ⟨l,_,_,fix,_⟩ := gh_larson_fibre_extension_grounded Z W e L sub g
  refine ⟨F,(frame.filters F).mpr ⟨v,Q₀,Q,T,_,⟨low,levy,g,l,fix⟩,fun p => ⟨?_,?_⟩⟩⟩
  · intro pf
    obtain ⟨q,_,rfl⟩ := (e.full Q p).mp (sub p pf)
    exact ⟨q,pf,rfl⟩
  · rintro ⟨q,hq,rfl⟩
    exact hq

#print axioms gh_kw_exact_prefix
#print axioms gh_kw_prefix_nonempty
end UltimateL.Intro.RankMarker
