import UltimateL_WoodinGHHcTruthScheme
import UltimateL_WoodinGHHcTruthDecoder

/-! ZF scheme for a club of native decoders at countable levels.
Both the defining HC formula and the resulting native decoder occur
as actual formulas in the derived statement. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative
open Pmax
variable {S κ T b w H R V L p q f h i x y A W : M.Domain}
variable (dc : Dc_d J w) (real : Baire_d J w R)
variable (φ : Kh_form_m 2)

noncomputable def ghHcSource (ψ : Formula 1 2) (cl : ψ.FreeClosed) : BinarySchema 0 :=
  ⟨closedₛ[lr_rel_closed_l _ (gh_raw_od_closed ψ cl) _ _ rfl (fun _ => rfl)]
    lr_rel_m (gh_raw_od_m ψ) .newest (fun _ : Fin 1 => .bound 1)⟩

theorem gh_hc_source_read (ψ : Formula 1 2) (cl : ψ.FreeClosed)
    (tr : M.TransitiveSet H) (xh : M.mem x H) :
    (ghHcSource ψ cl).denote (⟨Fin.elim0,fun _ => x⟩ : Env M 0) x H ↔
      GhNativeRootDecoder (M:=M) H x ψ := by
  let L := rt_model_l H ⟨⟨x,xh⟩⟩
  let η : Env L 1 := ⟨fun _ => ⟨x,xh⟩,fun _ => ⟨x,xh⟩⟩
  let ρ : Env M 0 := ⟨Fin.elim0,fun _ => x⟩
  simp only [ghHcSource,schema_eval]
  refine (sc_relative_sat_l tr _ _ (gh_raw_od_closed ψ cl)
    η ((ρ.push x).push H) .newest (fun _ : Fin 1 => .bound 1) rfl (fun _ => rfl)).trans ?_
  exact ⟨fun h => ⟨xh,h⟩,fun ⟨_,h⟩ => h⟩

noncomputable def ghHcRootTest (ψ : Rt_form_m 4) : BinarySchema 0 :=
  ghHcSource (ghHcDecode ψ) (gh_hc_decode_closed ψ)

attribute [local simp] ghHcLiteral_m_freeClosed

set_option maxHeartbeats 5400000 in
set_predicate GhHcTruthClub / ghHcTruthClub_m () bound in M using Z, Z.1, J, K, φ :=
  ⟪∀ w R κ A p S, baire_sat_l(w,R) → dc_sat_l(w) → Formula.satisfies_isOrdinal_iff(κ) →
    (∀ i, Formula.satisfies_isOrdinal_iff(i) → (i ∈ κ ↔ Formula.satisfies_cardinalLessOrEqual_iff(i,w))) →
    A ⊆ R → pair_sat_l(p,A,R) → tc_sat_l(p,S) →
    ∀ x ∈ R, ∀ q ∈ κ, (∀ y ∈ R, ghHcLiteral_sat_l(w,R,y,q) ↔ y = x) →
      ∃ H, Oc_club_d(κ,H) ∧ ∀ b ∈ H, ∃ T, Relative.ja_value_sat_l(S,b,T) ∧
        Formula.satisfies_isTransitive_iff(T) ∧ S ∈ T ∧ q ∈ T ∧ x ∈ T ∧
        binary_pred_anchor_l[ghClubNativeTest] (rowₛ[] , S, T, S) ∧
        binary_pred_anchor_l[ghHcRootTest (ghHcCompiled φ)] (rowₛ[] , x, T, x)⟫

noncomputable def ghHcTruthClubSentence : Sentence :=
  Sentence.ofFormula (ghHcTruthClub_m φ) (ghHcTruthClub_m_freeClosed φ)

set_option maxHeartbeats 4800000 in
theorem gh_hc_truth_club_derivation : Derives ZF (ghHcTruthClubSentence φ) := by
  apply FirstOrderSemantics.complete_l (complete_ext .extensionality)
  intro V W f
  apply (ghHcTruthClub_sat_l W φ (⟨Fin.elim0,f⟩ : Env V 0)).mpr
  intro w R κ A p S real dc ok law ar pair tc x xr q qk single
  have oq := ok.mem qk
  have seed : Seed (M:=V) A R S := ⟨p,pair,tc⟩
  have defn : GhHcDefines (M:=V) φ w R q x := fun y yr =>
    (single y yr).trans ⟨W.1.eq_of_same_members y x,fun h => h ▸ fun _ => Iff.rfl⟩
  obtain ⟨H,club,all⟩ := gh_hc_truth_club W dc real φ xr oq ((law q oq).mp qk) ar seed
    ⟨ok,law⟩ defn
  refine ⟨H,club,fun b bh => ?_⟩
  obtain ⟨T,lev⟩ := ja_value_exists_l S (ZF.models_kpi_l W) b
  obtain ⟨tt,⟨st,ready⟩,qt,root⟩ := all b bh T ⟨ok.mem (club.1.1 b bh),lev⟩
  have xt := root.choose
  exact ⟨T,lev,tt,st,qt,xt,(gh_club_test W tt st).mpr ready,
    (gh_hc_source_read _ (gh_hc_decode_closed (ghHcCompiled φ)) tt xt).mpr root⟩

#print axioms gh_hc_source_read
#print axioms gh_hc_truth_club_derivation
end UltimateL.Intro.RankMarker
