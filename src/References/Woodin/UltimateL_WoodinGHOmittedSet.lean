import UltimateL_WoodinGHCanonicalTest

/-! Collect the failures of the fixed test inside L(Γ,ℝ). In the
presence of trace equality this is a single universally Baire set. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Maximality
open UltimateL.Intro.Remark44.Bounded
open UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
private def ghOmitSlots (i : Fin 3) : Term 5 :=
  [.bound 1,.bound 3,.bound 4].get i

private noncomputable def ghOmitMatrix (φ : Rt_form_m 3) : Formula 1 4 :=
  .neg (.existsE (.conj (Formula.subset .newest (.bound 2))
    (rt_lower_m φ .newest (.bound 2) ghOmitSlots)))

private theorem ghOmitClosed (φ : Rt_form_m 3) : (ghOmitMatrix φ).FreeClosed := by
  have rt := rt_lower_closed_l φ (.newest : Term 5) (.bound 2) ghOmitSlots rfl rfl
    (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))
  exact ⟨(Formula.subset_freeClosed_iff .newest (.bound 2)).mpr ⟨rfl,rfl⟩,rt⟩

private noncomputable def ghOmitSchema (φ : Rt_form_m 3) : UnarySchema 3 :=
  ⟨closedₛ[ghOmitClosed φ] ghOmitMatrix φ⟩

include Z in
theorem gh_omit_set (R f g : M.Domain) (φ : Rt_form_m 3) :
    ∃ O, ∀ x, M.mem x O ↔ M.mem x R ∧ ¬ ∃ E, M.MemberSubset E R ∧
      Rt_truth_d E R φ (fun i => [x,f,g].get i) := by
  let ρ : Env M 3 := ⟨fun i => [R,f,g].get i,fun _ => R⟩
  obtain ⟨O,read⟩ := ZF.separates_l Z (ghOmitSchema φ) ρ R
  refine ⟨O,fun x => (read x).trans (and_congr_right fun _ => ?_)⟩
  simp only [ghOmitSchema,schema_eval,ghOmitMatrix,Formula.satisfies_neg_iff,
    Formula.satisfies_conj_iff,Formula.satisfies_exists_iff,Formula.satisfies_subset_iff,
    rt_lower_sat_l Z.1]
  refine not_congr (exists_congr fun E => and_congr_right fun _ => ?_)
  have eq : (fun i => (ghOmitSlots i).eval ((ρ.push x).push E)) = fun i => [x,f,g].get i :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))
  exact Iff.of_eq (congrArg (Rt_truth_d E R φ) eq)

variable {V : Structure.{0}} (C : V.Models ZFC)
local_alias "D" => ZFC.models_zf_l C

set_option maxHeartbeats 2200000 in
theorem gh_omitted_ub {w R Γ : V.Domain} (hr : Baire_d (pairs C) w R)
    (good : TopGamma (M := V) w R Γ) (trace : Trace (M := V) R Γ) :
    ∃ O, V.mem O Γ ∧ ∀ x, V.mem x O ↔ V.mem x R ∧ ¬ GhFixedPass C w R x := by
  obtain ⟨p,S,pair,tc,law⟩ := trace
  let t : Seed (M := V) Γ R S := ⟨p,fun y => (pair y).trans or_comm,tc⟩
  let B := la_model_zf_l S D t.transitive
  let L := relativeModel D S
  let U := t.real D
  let j := la_inner_l D t.transitive
  let e : FullMap L V := ⟨Subtype.val,j.inj,j.full⟩
  obtain ⟨v,hv⟩ := Wadge.reflect_reals D B j (r := U) hr
  obtain ⟨f,g,idx⟩ := kc_index_exists_l B hv.1
  have eq : w = e.map v := hr.1.eq_l D.1
    (image_omega_kp_l e.map e.inj e.full B (ZF.modelsKP D) hv.1)
  have ix : Kc_index_d (pairs C) w f.val g.val := eq.symm ▸ idx.image_l B D e.map e.inj e.full hv.1
  let φ := ghTraceReal decode decode_closed
  obtain ⟨O,read⟩ := gh_omit_set B U f g φ
  have sub : L.MemberSubset O U := fun x hx => ((read x).mp hx).1
  have os : V.MemberSubset O.val R := (image_subset_iff_l _ j.inj j.full).mpr sub
  refine ⟨O.val,(law _).mpr ⟨os,O.property⟩,?_⟩
  intro x
  by_cases hx : V.mem x R
  · let y : L.Domain := ⟨x,la_transitive_l S (ZF.models_kpi_l D) t.transitive (t.contains_right D) hx⟩
    apply (read y).trans
    refine and_congr_right fun _ => not_congr (Iff.trans ?_ (gh_fixed_pass_iff C ix).symm)
    let args : Fin 3 → L.Domain := fun i => [y,f,g].get i
    have same : e.map ∘ args = fun i => [x,f.val,g.val].get i :=
      funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))
    have move (E : L.Domain) : Rt_truth_d E U φ args ↔
        Rt_truth_d E.val R φ (fun i => [x,f.val,g.val].get i) :=
      (rt_truth_of_full_real_set e φ args).trans (Iff.of_eq (congrArg
        (Rt_truth_d (M := V) E.val R φ) same))
    constructor
    · rintro ⟨E,es,pass⟩
      have er : V.MemberSubset E.val R := (image_subset_iff_l _ j.inj j.full).mpr es
      exact ⟨E.val,trivial,er,((good E.val).mp ((law _).mpr ⟨er,E.property⟩)).2,(move E).mp pass⟩
    · rintro ⟨E,_,es,ub,pass⟩
      let F : L.Domain := ⟨E,((law E).mp ((good E).mpr ⟨es,ub⟩)).2⟩
      exact ⟨F,fun a ha => es a.val ha,(move F).mpr pass⟩
  · exact iff_of_false (fun h => hx (os x h)) (fun h => hx h.1)

#print axioms gh_omit_set
#print axioms gh_omitted_ub
end UltimateL.Intro.RankMarker
