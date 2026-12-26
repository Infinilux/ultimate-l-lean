import UltimateL_WoodinGHLarsonSmallCollapse
import UltimateL_WoodinGHLarsonFibreGeneric
import UltimateL_WoodinGHLarsonSuccessorFibreBound
import UltimateL_WoodinGHLarsonFibreAtomic

/-! Existence of the second collapse generic and a realization retaining
its actual filter and union. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {N M : Structure.{0}}

variable (C : N.Models ZFC) (Zₘ : M.Models ZF)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "I" => kp_pair_l (ZF.modelsKP Zₘ)

theorem gh_larson_small_collapse_exists_actual (e : FullMap N M)
    {w κ : N.Domain} {R₀ : N.Domain} {R : M.Domain}
    (real : Baire_d I (e.map w) R) (ad : AD_d I) (dc : Dc_d I (e.map w))
    (real₀ : Baire_d J w R₀) (fibre : M.MemberSubset (e.map R₀) R)
    (κo : N.IsHartogsNumber J κ w) :
    ∃ (B L : N.Domain) (H : M.Domain),
      Cond_order_d N B L B ∧ Fseq_space_d J w κ B ∧
      (∀ p q, Entry_d N p q L ↔ N.mem p B ∧ N.mem q B ∧ N.MemberSubset q p) ∧
      N.CardinalLessOrEqual J B κ ∧ M.MemberSubset H (e.map B) ∧
      Generic_d N B L B (fun p => M.mem (e.map p) H) := by
  have hw := real₀.1
  have ww := ZF.exists_inclusionInjection Z J (show N.MemberSubset w w from fun _ h => h)
  have wk := (κo.2 w (hw.isOrdinal K)).mpr ww
  have wi := ZF.exists_inclusionInjection Z J (κo.1.transitive.memberSubset wk)
  obtain ⟨B,L,space,order,read,size⟩ := gh_larson_small_collapse_order Z hw ⟨κo.isCardinal Z J,wi⟩
  obtain ⟨n,empty,nw⟩ := hw.1.1
  have fn : Fn0_d n κ n := ⟨fun p hp => (empty p hp).elim,fun i ii => (empty i ii).elim,
    fun i ii => (empty i ii).elim⟩
  have nb := (space n).mpr ⟨n,nw,fn0_function_l K fn⟩
  have neq : n ≠ B := fun e => KP.mem_irrefl_d K B (e ▸ nb)
  obtain ⟨f,hf⟩ := size
  obtain ⟨h,hh⟩ := gh_larson_hartogs_omega_into_baire Z C real₀ κo
  have small := ZF.exists_compositionInjection Z J hf hh
  obtain ⟨H,_,HB,g⟩ := gh_larson_fibre_generic_of_inner_real_sized_poset Zₘ Z e C real ad dc
    order small fibre nb neq
  exact ⟨B,L,H,order,space,read,⟨f,hf⟩,HB,g⟩

theorem gh_larson_small_collapse_actual_extension (e : FullMap N M)
    {w κ κp : N.Domain} {R₀ : N.Domain} {R : M.Domain}
    (real : Baire_d I (e.map w) R) (ad : AD_d I) (dc : Dc_d I (e.map w))
    (real₀ : Baire_d J w R₀) (fibre : M.MemberSubset (e.map R₀) R)
    (κo : N.IsHartogsNumber J κ w) (old : N.IsHartogsNumber J κp κ) :
    ∃ (B L : N.Domain) (H : M.Domain) (O : Cond_order_d N B L B)
      (g : Generic_d N B L B (fun p => M.mem (e.map p) H)),
      let G := fun p => M.mem (e.map p) H
      let E := extension_l N Z B L B G
      let ZE := preserves_zf_l O Z g
      let JE := kp_pair_l (ZF.modelsKP ZE)
      ∃ (b : N.Domain) (i : FullMap N E) (j : FullMap E M) (F T : E.Domain),
        N.CardinalLessOrEqual J B κ ∧ M.MemberSubset H (e.map B) ∧
        G b ∧ (∀ a s, Check_d N b a s → Qval_d N B L B G s (i.map a)) ∧
        j.map T = H ∧ (∀ a, j.map (i.map a) = e.map a) ∧
        E.IsSetFunctionFromTo JE F (i.map w) (i.map κ) ∧
        E.IsSetSurjectiveOnto JE F (i.map w) (i.map κ) ∧
        E.IsHartogsNumber JE (i.map κp) (i.map w) ∧
        (∀ p, G p ↔ N.mem p B ∧ E.MemberSubset (i.map p) F) ∧
        ∀ τ x, Qval_d N B L B G τ x → GhLarsonFibreValue e B τ H (j.map x) := by
  obtain ⟨B,L,H,O,space,read,size,HB,g⟩ :=
    gh_larson_small_collapse_exists_actual C Zₘ e real ad dc real₀ fibre κo
  let G := fun p => M.mem (e.map p) H
  let E := extension_l N Z B L B G
  obtain ⟨b,hb⟩ := g.inhabited
  obtain ⟨im,ic,ifull,ii⟩ := check_map_l O Z g hb
  let i : FullMap N E := ⟨im,ii,ifull⟩
  obtain ⟨j,T,tH,fixed,jread⟩ := gh_larson_fibre_extension_grounded Zₘ Z e O HB g
  have align a := fixed a (i.map a) ((gval_check_map_l O Z g hb im ic a (im a)).mpr rfl)
  have hw := real₀.1
  have ww := ZF.exists_inclusionInjection Z J (show N.MemberSubset w w from fun _ h => h)
  have kk := ZF.exists_inclusionInjection Z J (show N.MemberSubset κ κ from fun _ h => h)
  have wk := (κo.2 w (hw.isOrdinal K)).mpr ww
  have lt := (old.2 κ κo.1).mpr kk
  have wlt := old.1.transitive κ lt w wk
  obtain ⟨F,ff,fo,_,recovered⟩ := gh_larson_small_collapse_generic_union C O g hw space read ⟨w,wk⟩ hb i ic
  have first := gh_larson_small_collapse_first_uncountable C O g hw old wlt lt size hb i ic ff fo
  exact ⟨B,L,H,O,g,b,i,j,F,T,size,HB,hb,ic,tH,align,ff,fo,first,recovered,jread⟩

#print axioms gh_larson_small_collapse_exists_actual
#print axioms gh_larson_small_collapse_actual_extension
end UltimateL.Intro.RankMarker
