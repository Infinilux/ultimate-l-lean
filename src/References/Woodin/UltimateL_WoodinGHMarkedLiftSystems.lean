import UltimateL_WoodinGHFiniteStrict
import UltimateL_WoodinGHNegativeLiftSystems

/-! The finite marked reduction needs only a system on the original
code E. The ambient coded model and full-measure certificate may be
chosen separately at each requested cut budget. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.Remark44.Bounded
open UltimateL.Intro.WeakCollapse
universe v

variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "H" => hod_model_l Z
local_alias "W" => ZFC.models_zf_l (hod_zfc Z)

/-- A single negative presentation, with all ambient measure
properties materialized, at the indicated completeness bound. -/
def GhNegativeAt (w κ : H.Domain) (test : M.Domain → Prop) : Prop :=
  ∃ p indices Q S T D F : M.Domain, M.IsOrdinal p ∧
    Fseq_space_d J w.val w.val indices ∧ M.IsCartesianProduct J Q w.val p ∧
    Fseq_space_d J w.val Q S ∧ Tree_d S T ∧ Od_d T ∧ Od_d F ∧ Fn0_d indices D F ∧
    (∀ s n U, M.mem n w.val → Fn0_d n w.val s → Rd_entry_d s U F →
      ∃ X, Rq_words_d n p X ∧ Maximal_d (ℳ := M) X U ∧ Ed_complete_d κ.val X U) ∧
    StrongPrefixHomogeneity Z w.val p Q S T F ∧
    ∀ x, Fn0_d w.val w.val x → (Tp_projection_d J w.val w.val Q S T x ↔ ¬ test x)

set_option maxHeartbeats 450000 in
theorem gh_negative_at_of_full_lift
    {K₀ : Structure.{0}} (k : K₀.Models KP) (e : FullMap K₀ M)
    {w κ : H.Domain} (hw : H.IsOmega w) (wk : H.mem w κ) {test : M.Domain → Prop}
    (data : GhCodedFullNegative Z k e w κ test) :
    GhNegativeAt Z w κ test := by
  let j := ghHodIncl Z
  have ho := image_omega_kp_l j.map j.inj j.full W K hw
  have rows (s n U : M.Domain) (nw : M.mem n w.val) (fs : Fn0_d n w.val s) (entry : Rd_entry_d s U data.F) :
      ∃ X, Rq_words_d n data.p X ∧ Maximal_d (ℳ := M) X U ∧ Ed_complete_d κ.val X U := by
    obtain ⟨row⟩ := data.rows s n U nw fs entry
    exact row.ambient Z k e data.coding
  have hom := gh_strong_homogeneity_of_full_lifts Z ho (show M.mem w.val κ.val from wk)
    data.words data.table data.space (fun s n U nw fs su => by
      obtain ⟨X,words,ultra,_⟩ := rows s n U nw fs su
      exact ⟨X,words,ultra⟩) data.full
  exact ⟨data.p,data.indices,data.Q,data.G,data.T,data.C,data.F,data.ordinal,data.words,
    data.pair,data.space,data.tree,data.odT,data.odF,data.table,rows,hom,data.sign⟩

/-- This is a supply of the raw branch-lift certificates for only the
marked low code. It allows a fresh coded source model at each bound.
It is a descriptive input, not an axiom or a claimed consequence of
merely having a marked low code. -/
def GhMarkedFullLiftSupply : Prop := GhForRelative fun {N} B R =>
  ∀ w r f g x, GhCodeProblem B R w r f g x →
    ∀ E P, GhLowSolution B R w f g x E P →
      GhMarked B w.val R f.val g.val P →
      let H := hod_model_l B
      let L := ZFC.models_zf_l (hod_zfc B)
      ∀ d : RankCut L, ∀ k : (d.model L).Models ZFC, Ultimate (ZFC.models_zf_l k) →
        H.mem w d.X → H.mem r d.X →
        ∀ τ μ, H.IsOrdinal τ → H.IsOrdinal μ → H.mem τ d.α → H.mem μ d.α →
          ∃ κ : H.Domain, H.IsOrdinal κ ∧ H.mem w κ ∧ H.mem τ κ ∧ H.mem μ κ ∧
            ∃ K₀ : Structure.{0}, ∃ k₀ : K₀.Models KP, ∃ e : FullMap K₀ N,
              Nonempty (GhCodedFullNegative B k₀ e w κ (fun b => N.mem b E))

theorem gh_code_systems_of_marked_full_lifts (lifts : GhMarkedFullLiftSupply) :
    GhCodeSystems := by
  intro V C count pc ω R A S real sub ub t D w r f g x problem E P low mark
  dsimp only
  intro d k ult wD rD
  let B := la_model_zf_l S D t.transitive
  intro τ μ ot om tα mα
  obtain ⟨κ,ok,wk,tk,mk,K₀,k₀,e,⟨data⟩⟩ :=
    lifts V C count pc real sub ub t w r f g x problem E P low mark d k ult wD rD τ μ ot om tα mα
  exact ⟨κ,ok,wk,tk,mk,gh_negative_at_of_full_lift B k₀ e problem.2.1.1 wk data⟩

theorem gh_finite_strict_of_marked_full_lifts (minimum : GhUBMinimum)
    (basis : GhFiniteBasis) (lifts : GhMarkedFullLiftSupply)
    {V : Structure.{v}} (C : V.Models ZFC) (u : Ultimate (ZFC.models_zf_l C))
    {w R Γ S : V.Domain} (real : Baire_d (pairs C) w R) (good : TopGamma (M := V) w R Γ)
    (s : Seed (M := V) Γ R S) :
    (∀ A, V.mem A Γ → V.MemberSubset A R ∧ La_d S A) ∧
      ∃ A, V.MemberSubset A R ∧ La_d S A ∧ ¬ V.mem A Γ ∧
        ¬ UniversalBaire (M := V) w R A :=
  gh_finite_strict minimum basis (gh_code_systems_of_marked_full_lifts lifts) C u real good s

#print axioms gh_negative_at_of_full_lift
#print axioms gh_code_systems_of_marked_full_lifts
#print axioms gh_finite_strict_of_marked_full_lifts
end UltimateL.Intro.RankMarker
