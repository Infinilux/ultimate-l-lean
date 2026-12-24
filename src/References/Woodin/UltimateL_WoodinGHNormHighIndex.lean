import UltimateL_WoodinGHNormCopiedRoot
import UltimateL_WoodinGHNormHartogsOrder

/-! A fixed bounded fragment remembers a limit above omega below the
predecessor index. No preservation of the entire well-order and no
choice of a specific limit across different hulls is required. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 1400000

set_predicate GhNormHighIndex / ghNormHighIndex_m (γ) in M using K :=
  ⟪∃ b∈γ,KP.limit0_sat_l(b) ∧ ∃ o∈b,omega0_sat_l(o)⟫
theorem gh_norm_high_index_delta {d} (γ : Term d) : (ghNormHighIndex_m γ).IsDelta0 :=
 .existsMem _ <| .conj (KP.limit0_delta_l _) (.existsMem _ (omega0_delta_l _))
noncomputable def ghNormHighBlock : Formula 1 1 := ghNormHighIndex_m .newest
theorem gh_norm_high_block_closed : ghNormHighBlock.FreeClosed := ghNormHighIndex_m_freeClosed _ rfl
noncomputable def ghNormHighQueries : Lr_family := ghPureQueries ghNormHighBlock gh_norm_high_block_closed

theorem GhNormProperMicro.high_index {w R S α V U i X A H G C F γ V' U' X' : M.Domain}
    {extra : List M.Domain} {Φ : Lr_family} (m : GhNormProperMicro Z w R S α V U i X extra Φ A H G C F γ V' U' X')
    (inc : ∀q∈ghNormHighQueries,q∈Φ) (high : GhNormHighIndex (M:=M) α) : GhNormHighIndex (M:=M) γ := by
  have read (a : M.Domain) : Formula.satisfies ⟨fun _ : Fin 1=>a,fun _=>S⟩ ghNormHighBlock ↔ GhNormHighIndex (M:=M) a :=
    ghNormHighIndex_sat_l Z Z.1 _ _
  exact (read γ).mp ((m.fragment.transfer Z m.transitive m.collapse ghNormHighBlock gh_norm_high_block_closed
    (gh_norm_high_index_delta _) inc (fun _=>α) (fun _=>γ) (fun _=>m.index_image)).mp ((read α).mpr high))

attribute [local irreducible] ghNormExternalEval ghNormActualWindowRead
local_alias "ev" => ghNormExternalEval ghNormActualWindowRead

theorem gh_norm_selected_high_index {b : Basis M} {R x f g H B P S β U t α V : M.Domain}
    (bs : b.Valid Z R) (dc : Dc_d J b.w) (idx : Kc_index_d J b.w f g) (xr : M.mem x R)
    (sel : GhNormCanonicalFrame Z (b:=b) R (GhNormActualRaw Z ev b.w R b.T x f g) H B P S β U t)
    (lev : Ja_d S α V) (succ : M.SuccessorOf β α) : GhNormHighIndex (M:=M) α := by
  obtain ⟨Ω,one⟩ := ZF.exists_hartogsNumber Z J b.w
  obtain ⟨a,_,aJ,aS,low⟩ := gh_norm_selected_above_omega_one Z bs dc idx xr sel one
  have eq := succ.predecessor_eq Z.1 lev.1 aS
  subst a
  have ww : M.mem b.w Ω := (one.2 b.w (bs.reals.1.isOrdinal K)).mpr
    (by obtain ⟨I,id⟩ := ZF.exists_identityBijection Z J b.w;exact ⟨I,id.1⟩)
  exact ⟨Ω,low,co_hartogs_omega_limit_l K bs.reals.1 one,b.w,ww,(omega0_iff_l (ZF.models_kpi_l Z) bs.reals.1).mpr rfl⟩

#print axioms GhNormProperMicro.high_index
#print axioms gh_norm_selected_high_index
end UltimateL.Intro.RankMarker
