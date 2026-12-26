import UltimateL_WoodinGHOmittedSet

/-! A single-model obstruction for Remark 4.4. In a reflected model with
trace equality the omitted set consists exactly of the uncaptured reals.
No coding functions or real parameters occur in the obstruction. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Maximality
open UltimateL.Intro.Remark44.Bounded
open UltimateL.Intro.WeakCollapse

variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "W" => ZFC.models_zf_l (hod_zfc Z)
variable (d : RankCut W)
local_alias "K" => d.model W
variable (k : K.Models ZFC)
local_alias "D" => ZFC.models_zf_l k

theorem gh_pass_iff_capture_in_cut (minimum : GhMinimumIn k)
    {v r Γ x : K.Domain} (real : Baire_d (pairs k) v r)
    (good : TopGamma (M := K) v r Γ) (trace : Trace (M := K) r Γ) (xr : K.mem x r) :
    GhFixedPass k v r x ↔ RealCapture D r Γ x := by
  refine ⟨?_,gh_fixed_of_capture k real good trace xr⟩
  rintro ⟨f,g,idx,hit⟩
  exact (gh_fixed_cut_descent Z d k minimum real xr idx hit).capture _ _ _ real good xr

/-- The test only quantifies over one UB set at a time. There is no
parameter naming a missed real or a comparison model. -/
def GhCanonicalOmission : Prop :=
  ∃ (V : Structure.{0}) (C : V.Models ZFC),
    (∃ h : Nat → V.Domain, Function.Surjective h) ∧ Ultimate (ZFC.models_zf_l C) ∧
    ∃ w R Γ O, Baire_d (pairs C) w R ∧ TopGamma (M := V) w R Γ ∧
      V.mem O Γ ∧ (∃ x, V.mem x O) ∧
      (∀ x, V.mem x O ↔ V.mem x R ∧ ¬ GhFixedPass C w R x) ∧
      (∀ x, V.mem x O ↔ V.mem x R ∧ ¬ RealCapture (ZFC.models_zf_l C) R Γ x)

set_option maxHeartbeats 1800000 in
theorem gh_canonical_omission_of_trace
    {N : Structure.{0}} (cm : N.Models ultimateZFC) (tr : N.SatisfiesSentence traceSentence) :
    GhCanonicalOmission := by
  obtain ⟨V,C,_,cnt,_,_,_,S,_,_,_,s,d,eqK⟩ := simultaneous N cm
  let D := ZFC.models_zf_l C
  let B := la_model_zf_l S D s.transitive
  let HZ := ZFC.models_zf_l (hod_zfc B)
  let K := d.model HZ
  obtain ⟨k,uk⟩ := models_ultimateZFC.mp (eqK.transfer (rank_ext HZ d) cm)
  have small := gh_count_submodel (V := V) (N := K) cnt
    (fun a => a.val.val.val) (fun _ _ h => Subtype.ext (Subtype.ext (Subtype.ext h)))
  have trace := (eqK traceSentence).mp tr
  have minimum : GhMinimumIn k := gh_minimum_in_of_trace k small uk.woodins trace
  obtain ⟨v,r,Γ,real,good,law⟩ := (satisfies_trace (ZFC.models_zf_l k)).mp trace
  obtain ⟨O,ub,read⟩ := gh_omitted_ub k real good law
  have exactSet (x) : K.mem x O ↔ K.mem x r ∧
      ¬ RealCapture (ZFC.models_zf_l k) r Γ x :=
    (read x).trans (and_congr_right fun xr =>
      not_congr (gh_pass_iff_capture_in_cut B d k minimum real good law xr))
  obtain ⟨x,xr,miss⟩ := uncaptured_of_trace k uk.woodins real good law
  exact ⟨K,k,small,uk,v,r,Γ,O,real,good,ub,⟨x,(exactSet x).mpr ⟨xr,miss⟩⟩,read,exactSet⟩

theorem gh_separation_of_no_canonical_omission (no : ¬ GhCanonicalOmission) :
    Derives ultimateZFC (negative traceSentence) := by
  apply FirstOrderSemantics.complete_l (complete_ext (.inl (.zf .extensionality)))
  intro N cm
  exact satisfies_negative.mpr (fun tr => no (gh_canonical_omission_of_trace cm tr))

#print axioms gh_pass_iff_capture_in_cut
#print axioms gh_canonical_omission_of_trace
#print axioms gh_separation_of_no_canonical_omission
end UltimateL.Intro.RankMarker
