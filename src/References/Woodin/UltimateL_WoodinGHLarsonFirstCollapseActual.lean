import UltimateL_WoodinGHLarsonClosedCHStage
import UltimateL_WoodinGHLarsonFibreAtomic
import UltimateL_WoodinGHLarsonFibreGeneric

/-! The first genuine closed collapse, inside the original ambient model. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {N M : Structure.{0}} (C : N.Models ZFC) (Zₘ : M.Models ZF)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "I" => kp_pair_l (ZF.modelsKP Zₘ)

theorem gh_larson_first_collapse_actual (e : FullMap N M)
    {w Ω A R₀ : N.Domain} {R : M.Domain}
    (real : Baire_d I (e.map w) R) (ad : AD_d I) (dc : Dc_d I (e.map w))
    (real₀ : Baire_d J w R₀) (fibre : M.MemberSubset (e.map R₀) R)
    (pow : N.IsPowerSetOf A w) (first : N.IsHartogsNumber J Ω w) :
    ∃ (B L : N.Domain) (H : M.Domain) (d : GhLarsonClosedCH C w A Ω B L)
      (g : Generic_d N B L B (fun p => M.mem (e.map p) H)),
      let E := extension_l N Z B L B (fun p => M.mem (e.map p) H)
      let ZE := preserves_zf_l d.order Z g
      let JE := kp_pair_l (ZF.modelsKP ZE)
      ∃ (i : FullMap N E) (j : FullMap E M) (F f : E.Domain),
        M.MemberSubset H (e.map B) ∧
        (∀ a, j.map (i.map a) = e.map a) ∧
        (∀ a x, Gval_d N B L B (fun p => M.mem (e.map p) H) a x → j.map x = e.map a) ∧
        E.IsOmega (i.map w) ∧ E.IsPowerSetOf (i.map A) (i.map w) ∧
        E.IsHartogsNumber JE (i.map Ω) (i.map w) ∧ CH_d JE ∧
        E.IsSetFunctionFromTo JE F (i.map Ω) (i.map A) ∧
        E.IsSetBijectionFromTo JE f (i.map Ω) (i.map A) ∧
        (∀ x y, Entry_d E x y F ↔ ∃ p, M.mem (e.map p) H ∧
          ∃ a b, Entry_d N a b p ∧ i.map a = x ∧ i.map b = y) ∧
        ∀ τ x, Qval_d N B L B (fun p => M.mem (e.map p) H) τ x →
          GhLarsonFibreValue e B τ H (j.map x) := by
  obtain ⟨B,L,d⟩ := gh_larson_closed_ch_setup C real₀.1 pow first
  obtain ⟨a,ae,_⟩ := real₀.1.1.1
  have ab := (d.conditions a).mpr (coll_empty_l J ae)
  have neq : a ≠ B := fun eq => KP.mem_irrefl_d K B (eq ▸ ab)
  obtain ⟨m,mi⟩ := d.size
  obtain ⟨n,ni⟩ := gh_larson_subsets_of_omega_into_reals Z real₀ (fun a aa => (pow a).mp aa)
  have size := ZF.exists_compositionInjection Z J mi ni
  obtain ⟨H,_,HB,g⟩ := gh_larson_fibre_generic_of_inner_real_sized_poset Zₘ Z e C real ad dc
    d.order size fibre ab neq
  obtain ⟨j,_,_,jfixed,jvalue⟩ := gh_larson_fibre_extension_grounded Zₘ Z e d.order HB g
  obtain ⟨b,i,F,_,_,f,bg,ic,ωE,pe,he,ch,ff,_,entries,_,_,bij,_⟩ :=
    gh_larson_closed_ch_generic C d g
  have align a := jfixed a (i.map a) ((gval_check_map_l d.order Z g bg i.map ic a (i.map a)).mpr rfl)
  exact ⟨B,L,H,d,g,i,j,F,f,HB,align,jfixed,ωE,pe,he,ch,ff,bij,entries,jvalue⟩

#print axioms gh_larson_first_collapse_actual
end UltimateL.Intro.RankMarker
