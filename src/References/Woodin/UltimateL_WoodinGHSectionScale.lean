import UltimateL_WoodinGHSemiscale

/-! Apply an OD semiscale only to the one formula coding real names of
witnesses, with its original HOD parameters. The projection and HC
comparison follow in the actual relative model. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "H" => hod_model_l Z
local_alias "W" => ZFC.models_zf_l (hod_zfc Z)
local_alias "I" => kp_pair_l (ZF.modelsKP W)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
open UltimateL.Intro.WeakCollapse

def GhODSemiscale (ω R : M.Domain) (test : M.Domain → Prop) : Prop :=
  ∃ δ P G, M.IsOrdinal δ ∧ M.IsCartesianProduct J P ω δ ∧
    Od_d G ∧ GhSemiscale Z ω R P G test

theorem gh_tree_of_semiscale {ω R : M.Domain} {test : M.Domain → Prop}
    (real : Baire_d J ω R) (choice : Rcc_d J ω R)
    (h : GhODSemiscale Z ω R test) :
    ∃ δ P F T, M.IsOrdinal δ ∧ M.IsCartesianProduct J P ω δ ∧
      Fseq_space_d J ω P F ∧ Tree_d F T ∧ Od_d T ∧
      ∀ b, Tp_projection_d J ω ω P F T b ↔ test b := by
  obtain ⟨δ,P,G,ord,prod,od,sc⟩ := h
  obtain ⟨F,fs⟩ := ZF.fseq_space_exists_l J Z real.1 P
  obtain ⟨T,tree,read⟩ := gh_norm_tree Z F G
  exact ⟨δ,P,F,T,ord,prod,fs,tree,gh_norm_tree_od Z real.1 ord prod fs od read,
    gh_norm_tree_projection Z real choice fs sc read⟩

def GhHCSection {n : Nat} (ω R E : M.Domain) (φ : Kh_form_m (n+1))
    (v : Fin n → M.Domain) (b : M.Domain) : Prop :=
  M.mem b R ∧ Kh_truth_d E (Kh_counted_d ω) φ (Fin.cases b v)

def GhSectionScales : Prop := GhForRelative fun Z R =>
  ∀ w r f g x, GhCodeProblem Z R w r f g x → ∀ E P, GhLowSolution Z R w f g x E P →
    ∀ z, (∀ a, ¬ (hod_model_l Z).mem a z) → (hod_model_l Z).mem z w →
    ∀ {n : Nat} (φ : Kh_form_m (n+1)) (v : Fin n → (hod_model_l Z).Domain),
      (∀ i, Kh_counted_d w (v i)) →
      let args := ghNamedArgs w.val z.val f.val g.val (Subtype.val ∘ v)
      let query := GhHCSection w.val R E (ghNamedHC φ) args
      (∃ b, query b) → GhODSemiscale Z w.val R query

theorem gh_sections_of_scales (scales : GhSectionScales) : GhSectionTrees := by
  intro V C count pc ω R A S real sub ub t D w r f g x problem E P solution z hz zw n φ v hv query ne
  let L := relativeModel D S
  let B := la_model_zf_l S D t.transitive
  let U := t.real D
  have j := la_inner_l D t.transitive
  let e : FullMap L V := ⟨Subtype.val,j.inj,j.full⟩
  let i := ghHodIncl B
  let HZ := ZFC.models_zf_l (hod_zfc B)
  have up := problem.1
  have eq : ω = e.map w.val := real.1.eq_l D.1
    (image_omega_kp_l e.map e.inj e.full B (ZF.modelsKP D) up.1)
  have full : Baire_d (pairs C) (e.map w.val) (e.map U) := eq ▸ real
  have choice := gh_choice_of_full_reals B C e up full
  have idx := problem.2.2.1.image_l HZ B i.map i.inj i.full problem.2.1.1
  let args := ghNamedArgs (M := L) w.val z.val f.val g.val (Subtype.val ∘ v)
  let test := GhHCSection (M := L) w.val U E (ghNamedHC φ) args
  have same (b : L.Domain) : query b ↔ test b := by
    by_cases br : L.mem b U
    · exact (gh_named_hc_iff B (E := E) up (z := z.val) zw idx br φ (Subtype.val ∘ v)).trans
        (and_iff_right br).symm
    · exact ⟨fun h => (br h.1).elim,fun h => (br h.1).elim⟩
  obtain ⟨δ,Q,F,T,ord,prod,fs,tree,ot,proj⟩ := gh_tree_of_semiscale B up choice
    (test := test) (scales V C count pc real sub ub t w r f g x problem E P solution z hz zw
      φ v hv (ne.imp fun b h => (same b).mp h))
  exact ⟨δ,Q,F,T,ord,prod,fs,tree,ot,fun b => (proj b).trans (same b).symm⟩

theorem gh_separation_of_scales (minimum : GhUBMinimum) (basis : GhGraphBasis)
    (scales : GhSectionScales) (columns : GhColumnSystems) :
    Derives ultimateZFC (negative traceSentence) :=
  gh_graph_separation minimum basis (gh_sections_of_scales scales) columns

#print axioms gh_tree_of_semiscale
#print axioms gh_sections_of_scales
#print axioms gh_separation_of_scales
end UltimateL.Intro.RankMarker
