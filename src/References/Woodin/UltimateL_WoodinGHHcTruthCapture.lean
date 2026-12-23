import UltimateL_WoodinGHHcTruthActual

/-! Internal construction of HC and specialization to native
ordinal definitions. Unlike a rank-layer descent, this argument does
not assume HC itself is an element of a countable Jensen level. -/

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
variable {S κ C T b w H R V p q f h i u x A W : M.Domain}
variable (dc : Dc_d J w) (real : Baire_d J w R)

variable (inp out : BinarySchema 0)

set_option maxHeartbeats 5600000 in
set_predicate GhHcCapture / ghHcCapture_m () bound in M using Z, Z.1, J, K :=
  ⟪∀ w R κ A p S, baire_sat_l(w,R) → dc_sat_l(w) → Formula.satisfies_isOrdinal_iff(κ) →
    (∀ i, Formula.satisfies_isOrdinal_iff(i) → (i ∈ κ ↔ Formula.satisfies_cardinalLessOrEqual_iff(i,w))) →
    A ⊆ R → pair_sat_l(p,A,R) → tc_sat_l(p,S) →
    ∃ H, (∀ u, u ∈ H ↔ ∃ T h, Kc_cover_d(w,T,h,u)) ∧ Formula.satisfies_isTransitive_iff(H) ∧
      rd_closed_sat_l(H) ∧ w ∈ H ∧ R ⊆ H ∧
      (∀ i, Formula.satisfies_isOrdinal_iff(i) → (i ∈ H ↔ i ∈ κ)) ∧
      ∀ x ∈ R, binary_pred_anchor_l[inp] (rowₛ[] , x, H, x) →
        ∃ C, Oc_club_d(κ,C) ∧ ∀ b ∈ C, ∃ T, Relative.ja_value_sat_l(S,b,T) ∧
          Formula.satisfies_isTransitive_iff(T) ∧ S ∈ T ∧ x ∈ T ∧
          binary_pred_anchor_l[ghClubNativeTest] (rowₛ[] , S, T, S) ∧
          binary_pred_anchor_l[out] (rowₛ[] , x, T, x)⟫

noncomputable def ghHcCaptureSentence : Sentence :=
  Sentence.ofFormula (ghHcCapture_m inp out) (ghHcCapture_m_freeClosed inp out)

variable (ψ : Formula 1 2) (cl : ψ.FreeClosed)
local_alias "Source" => Kh_form_m.of_formula_l ψ cl

set_option maxHeartbeats 4800000 in
theorem gh_hc_capture_derivation : Derives ZF (ghHcCaptureSentence
    (ghHcSource ψ cl) (ghHcRootTest (ghHcCompiled Source))) := by
  apply FirstOrderSemantics.complete_l (complete_ext .extensionality)
  intro V W f
  apply (ghHcCapture_sat_l W (ghHcSource ψ cl) (ghHcRootTest (ghHcCompiled Source))
    (⟨Fin.elim0,f⟩ : Env V 0)).mpr
  intro w R κ A p S real dc ok law ar pair tc
  obtain ⟨H,h⟩ := gh_hc_exists W dc real
  have tr := gh_hc_space_transitive h
  have sub := gh_hc_space_reals W real h
  refine ⟨H,h,tr,gh_hc_space_closed W dc real h,(h w).mpr (gh_counted_omega_reals W real.1).1,sub,
    fun i oi => (gh_hc_space_ord W real.1 h oi).trans (law i oi).symm,?_⟩
  intro x xr read
  obtain ⟨q,oq,sq,defn⟩ := gh_hc_space_defines W real h ψ cl
    ((gh_hc_source_read ψ cl tr (sub x xr)).mp read)
  obtain ⟨C,club,all⟩ := gh_hc_truth_club W dc real Source xr oq sq ar (S:=S) ⟨p,pair,tc⟩
    ⟨ok,law⟩ defn
  refine ⟨C,club,fun b bh => ?_⟩
  obtain ⟨T,lev⟩ := ja_value_exists_l S (ZF.models_kpi_l W) b
  obtain ⟨tt,⟨st,ready⟩,_,root⟩ := all b bh T ⟨ok.mem (club.1.1 b bh),lev⟩
  exact ⟨T,lev,tt,st,root.choose,(gh_club_test W tt st).mpr ready,
    (gh_hc_source_read _ (gh_hc_decode_closed (ghHcCompiled Source)) tt root.choose).mpr root⟩

#print axioms gh_hc_capture_derivation
end UltimateL.Intro.RankMarker
