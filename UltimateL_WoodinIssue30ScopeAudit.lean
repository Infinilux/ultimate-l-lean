import UltimateL_Intro_PointwiseSentence
import UltimateL_WoodinGHFamilyAlternatives
import UltimateL_WoodinGHTraceHeight
import UltimateL_WoodinGHMeasuredDescent
import YesMetaZFC.Model.SetTheory.ProjectReflection
import YesMetaZFC.Model.SetTheory.ProjectCompleteness
import YesMetaZFC.SetTheory.Descriptive.Game.GameShift
import YesMetaZFC.SetTheory.InnerModel.Relative.RealTemplateSyntax

/-! Scope check for issue 30. This file does not assume or prove any
reflection theorem. Countability is *external*, and the validity premise
includes every countable model, with no well-foundedness restriction. -/
namespace UltimateL.Intro.RankMarker.Issue30Audit
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive Pmax
open UltimateL.Intro.Remark44.Bounded

theorem zfad_derivation_iff_countable (s : Sentence) :
    Derives ZFAD s ↔
      ∀ M : Structure.{0}, M.Models ZFAD →
        (∃ e : Nat → M.Domain, Function.Surjective e) → M.SatisfiesSentence s := by
  constructor
  · exact fun pr _ h _ => FirstOrderSemantics.sound_l h pr
  intro valid
  apply FirstOrderSemantics.complete_l (complete_ext (.zf .extensionality))
  intro M m env
  let ρ : Env M 0 := ⟨Fin.elim0,env⟩
  obtain ⟨N,_,th,η,tr,cnt⟩ := FirstOrderSemantics.countable_env_l M m.1 ρ
  apply (tr s.formula s.freeClosed).mpr
  have same : (⟨Fin.elim0,η.free⟩ : Env N 0).bound = η.bound :=
    funext (fun i => i.elim0)
  exact (Formula.closed_env_l s.formula s.freeClosed same).mp
    (valid N ((th ZFAD).mpr m) cnt η.free)

/-- Independent slot audit for any finite real template, in particular
    the existing ghTraceReal decode decode_closed. No external real or
    preassigned E is a free parameter of the resulting existential. -/
noncomputable def body (p : Rt_form_m 3) : Formula 1 5 :=
  .conj (Formula.forallMem (.bound 0) (.mem .newest (.bound 2)))
    (rt_lower_m p .newest (.bound 1) (fun i => [.bound 2,.bound 3,.bound 4].get i))

theorem body_delta (p : Rt_form_m 3) : (body p).IsDelta0 :=
  .conj (.forallMem _ (.mem _ _)) (rt_lower_delta_l ..)

theorem body_closed (p : Rt_form_m 3) : (body p).FreeClosed := by
  exact ⟨⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩,rt_lower_closed_l _ _ _ _ rfl rfl
    (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0))))⟩

theorem matrix_iff {M : Structure.{0}} (ext : Extensional M) (p : Rt_form_m 3)
    (R x f g E : M.Domain) :
    Formula.satisfies ((⟨fun i => [R,x,f,g].get i,fun _ => R⟩ : Env M 4).push E) (body p) ↔
      M.MemberSubset E R ∧ Rt_truth_d E R p (fun i => [x,f,g].get i) := by
  let ρ := (⟨fun i => [R,x,f,g].get i,fun _ => R⟩ : Env M 4).push E
  let v : Fin 3 → Term 5 := fun i => [.bound 2,.bound 3,.bound 4].get i
  have ev : (fun i => (v i).eval ρ) = (fun i : Fin 3 => [x,f,g].get i) :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))
  refine (Formula.satisfies_conj_iff ..).trans (and_congr ?_ ?_)
  · exact (Formula.satisfies_forallMem_iff ..).trans
      (forall_congr' fun _ => imp_congr_right fun _ => Formula.satisfies_mem_iff ..)
  · exact (rt_lower_sat_l ext p ρ .newest (.bound 1) v).trans
      (Iff.of_eq (congrArg (Rt_truth_d E R p) ev))

theorem one_realset_iff {M : Structure.{0}} (ext : Extensional M) (p : Rt_form_m 3)
    (R x f g : M.Domain) :
    Formula.satisfies (⟨fun i => [R,x,f,g].get i,fun _ => R⟩ : Env M 4) (.existsE (body p)) ↔
      ∃ E, M.MemberSubset E R ∧ Rt_truth_d E R p (fun i => [x,f,g].get i) :=
  (Formula.satisfies_exists_iff ..).trans (exists_congr (matrix_iff ext p R x f g))

noncomputable def fixedBody := body (ghTraceReal decode decode_closed)

theorem fixed_format : fixedBody.IsDelta0 ∧ fixedBody.FreeClosed :=
  ⟨body_delta _, body_closed _⟩

theorem fixed_goal_iff {M : Structure.{0}} (ext : Extensional M)
    (R x f g : M.Domain) :
    Formula.satisfies (⟨fun i => [R,x,f,g].get i,fun _ => R⟩ : Env M 4) (.existsE fixedBody) ↔
      ∃ E, M.MemberSubset E R ∧ GhFixedGoal (M:=M) x f g E R :=
  one_realset_iff ext (ghTraceReal decode decode_closed) R x f g

theorem fixed_graph_iff {M : Structure.{0}} (Z : M.Models ZF)
    {w R x f g : M.Domain} (real : Baire_d (kp_pair_l (ZF.modelsKP Z)) w R)
    (dc : Dc_d (kp_pair_l (ZF.modelsKP Z)) w)
    (idx : Kc_index_d (kp_pair_l (ZF.modelsKP Z)) w f g) (xr : M.mem x R) :
    Formula.satisfies (⟨fun i => [R,x,f,g].get i,fun _ => R⟩ : Env M 4) (.existsE fixedBody) ↔
      ∃ E, M.MemberSubset E R ∧ GhTraceGraph Z w R f g x E decode := by
  refine (fixed_goal_iff Z.1 R x f g).trans (exists_congr fun E => and_congr_right fun sub => ?_)
  exact gh_trace_real_truth_dc Z real dc idx sub xr decode decode_closed

/-- External enumeration is inherited via subtype inclusion, not using
    any enumeration inside the object model. -/
theorem traced_countable : GhTraced fun {L} _ _ =>
    ∃ e : Nat → L.Domain, Function.Surjective e := by
  intro V C cnt _ _ _ _ _ _ _ _ _ t D
  exact gh_count_submodel (V := V) (N := relativeModel D _) cnt
    Subtype.val (fun _ _ h => Subtype.ext h)

#print axioms zfad_derivation_iff_countable
#print axioms body_delta
#print axioms body_closed
#print axioms matrix_iff
#print axioms one_realset_iff
#print axioms fixed_format
#print axioms fixed_goal_iff
#print axioms fixed_graph_iff
#print axioms traced_countable
end UltimateL.Intro.RankMarker.Issue30Audit
