import UltimateL_WoodinGHLocalPiece

/-! Decode the fixed test directly in the ambient universe. No rank cut,
outer model, simultaneous reflection or assumption of Ultimate-L is used
in the identification of its failure set. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Maximality
open UltimateL.Intro.Remark44.Bounded
open UltimateL.Intro.WeakCollapse
variable {V : Structure.{0}} (C : V.Models ZFC)
local_alias "D" => ZFC.models_zf_l C
local_alias "J" => pairs C

set_option maxHeartbeats 2200000 in
theorem gh_capture_of_pass (minimum : GhMinimumIn C) {w R Γ x : V.Domain}
    (real : Baire_d J w R) (good : TopGamma (M := V) w R Γ) (xr : V.mem x R)
    (hit : GhFixedPass C w R x) : RealCapture D R Γ x := by
  obtain ⟨f,g,idx,E,_,er,ub,pass⟩ := hit
  let refl : FullMap V V := ⟨id,fun _ _ h => h,fun a y =>
    ⟨fun h => ⟨y,h,rfl⟩,fun ⟨_,h,eq⟩ => eq ▸ h⟩⟩
  obtain ⟨P,test,mark⟩ :=
    (gh_trace_real_truth D C refl real real idx er xr decode decode_closed).mp pass
  have code := gh_code_of_graph_test D C refl real real idx decode_closed test
  have choice := gh_choice_of_full_reals D C refl real real
  obtain ⟨Y,G,B,T,low,sb,seed,⟨ty,ready⟩,law,red⟩ :=
    gh_native_marked_parameter D real idx choice code mark
  have cert := Reduction.ub_preimage D real ub red
  obtain ⟨β,_,lev,_,_⟩ := gh_ready_limit D low.transitive ty ready
  apply level_capture D real xr ((good B).mpr ⟨sb,cert⟩) seed lev law
  let L := relativeModel D T
  let W := la_model_zf_l T D seed.transitive
  let incl := la_inner_l D seed.transitive
  let e : FullMap L V := ⟨Subtype.val,incl.inj,incl.full⟩
  let a : L.Domain := ⟨B,seed.contains_left D⟩
  let y : L.Domain := ⟨Y,la_layer_l T (ZF.models_kpi_l D) lev⟩
  obtain ⟨s,ss⟩ := seed_exists W a (seed.real D)
  have eq : e.map s = T := (ss.image D W incl).unique D seed
  have native : ∃ h : V.mem (e.map s) (e.map y), GhReadyAt (M := V) (e.map s) (e.map y) h := by
    rw [eq]
    exact ⟨ty,ready⟩
  obtain ⟨hs,rdy⟩ := native
  obtain ⟨trY,hS,ok⟩ := gh_ready_pull W D e low.transitive hs rdy
  obtain ⟨v,hr⟩ := Wadge.reflect_reals D W incl (r := seed.real D) real
  obtain ⟨F,fin⟩ := ZF.fseq_space_exists_l (kp_pair_l (ZF.modelsKP W)) W hr.1 v
  obtain ⟨_,ord,tag⟩ := gh_degree_exists W (minimum real sb cert seed v F hr fin)
    (A := a) (fun z hz => sb z.val hz)
  exact gh_od_of_degree W hr fin (A := a) (fun z hz => sb z.val hz) ss trY hS ok ord tag

theorem gh_ambient_pass_iff (cnt : ∃ f : Nat → V.Domain, Function.Surjective f)
    (pc : Wd_proper_d J) {w R Γ x : V.Domain}
    (real : Baire_d J w R) (good : TopGamma (M := V) w R Γ)
    (trace : Trace (M := V) R Γ) (xr : V.mem x R) :
    GhFixedPass C w R x ↔ RealCapture D R Γ x :=
  ⟨gh_capture_of_pass C (gh_minimum_in_of_trace C cnt pc
    ((satisfies_trace D).mpr ⟨w,R,Γ,real,good,trace⟩)) real good xr,
    gh_fixed_of_capture C real good trace xr⟩

theorem gh_ambient_omission (cnt : ∃ f : Nat → V.Domain, Function.Surjective f)
    (pc : Wd_proper_d J) {w R Γ : V.Domain}
    (real : Baire_d J w R) (good : TopGamma (M := V) w R Γ)
    (trace : Trace (M := V) R Γ) :
    ∃ O, V.mem O Γ ∧ (∃ x, V.mem x O) ∧
      (∀ x, V.mem x O ↔ V.mem x R ∧ ¬ GhFixedPass C w R x) ∧
      (∀ x, V.mem x O ↔ V.mem x R ∧ ¬ RealCapture D R Γ x) := by
  obtain ⟨O,ub,read⟩ := gh_omitted_ub C real good trace
  have miss (x) : V.mem x O ↔ V.mem x R ∧ ¬ RealCapture D R Γ x :=
    (read x).trans (and_congr_right fun xr =>
      not_congr (gh_ambient_pass_iff C cnt pc real good trace xr))
  obtain ⟨x,xr,hx⟩ := uncaptured_of_trace C pc real good trace
  exact ⟨O,ub,⟨x,(miss x).mpr ⟨xr,hx⟩⟩,read,miss⟩

#print axioms gh_capture_of_pass
#print axioms gh_ambient_pass_iff
#print axioms gh_ambient_omission
end UltimateL.Intro.RankMarker
