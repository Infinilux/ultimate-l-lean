import UltimateL_WoodinGHFiniteBasis
import UltimateL_WoodinGHMapCover

/-! Strict inclusion with no separate section-tree or scale assumption.
The finite relational basis is used first on the marked sentence,
then on the particular witness and counterexample sections it needs. -/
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
universe v

/-- The Wadge minimum is needed only in the named smaller model. -/
def GhLocalDescent : Prop :=
  ∀ (V : Structure.{0}) (C : V.Models ZFC),
    (∃ f : Nat → V.Domain, Function.Surjective f) → Ultimate (ZFC.models_zf_l C) →
    ∀ w R A S, Baire_d (pairs C) w R → V.MemberSubset A R →
      UniversalBaire (M := V) w R A → ∀ t : Seed (M := V) A R S,
      let Z := ZFC.models_zf_l C
      let H := ZFC.models_zf_l (relativeHOD_zfc Z t.transitive)
      ∀ d : RankCut H, ∀ k : (d.model H).Models ZFC, Ultimate (ZFC.models_zf_l k) →
        GhMinimumIn k → ∀ v r, Baire_d (pairs k) v r → ∀ x, (d.model H).mem x r →
          ¬ L_d (M := d.model H) x → V.mem x.val.val.val R →
          Od_d (M := relativeModel Z S) x.val.val →
          CodedWitness H d (ZFC.models_zf_l k) v r x

variable (minimum : GhUBMinimum) (basis : GhFiniteBasis) (systems : GhCodeSystems)
include basis

set_option maxHeartbeats 2400000 in
/-- With the basis alone, construct the actual HOD trace and verify
its graph sentence. No generic coverage is used to reach this point. -/
theorem gh_finite_trace_ready {V : Structure.{0}} (C : V.Models ZFC)
    (count : ∃ f : Nat → V.Domain, Function.Surjective f) (u : Ultimate (ZFC.models_zf_l C))
    {ω R A S} (hr : Baire_d (pairs C) ω R) (sub : V.MemberSubset A R)
    (ub : UniversalBaire (M := V) ω R A) (t : Seed (M := V) A R S) :
    let D := ZFC.models_zf_l C
    let B := la_model_zf_l S D t.transitive
    let HZ := ZFC.models_zf_l (hod_zfc B)
    ∀ d : RankCut HZ, ∀ k : (d.model HZ).Models ZFC,
    ∀ {v r x}, Baire_d (pairs k) v r → (d.model HZ).mem x r →
      V.mem x.val.val.val R → Od_d (M := relativeModel D S) x.val.val →
      ∃ f g E P T,
        GhCodeProblem B (t.real D) v.val r.val f g x.val ∧
        GhLowSolution B (t.real D) v.val f g x.val E P ∧
        GhMarked B v.val.val (t.real D) f.val g.val P ∧
        (∀ b, (hod_model_l B).mem b T ↔ (hod_model_l B).mem b r.val ∧
          (relativeModel D S).mem b.val E) ∧
        ∃ φ : Formula 1 2, φ.FreeClosed ∧ GhTraceGraph HZ v.val r.val f g x.val T φ := by
  intro D B HZ d k v r x real xr out od
  let K := hod_model_l B
  have lower := cut_baire_up HZ d (ZFC.models_zf_l k) real
  obtain ⟨f,g,idx⟩ := kc_index_exists_l HZ lower.1
  obtain ⟨upper,choice,existsCode⟩ := gh_relative_code C hr sub t (x := x.val) lower.1 idx out od
  have problem : GhCodeProblem B (t.real D) v.val r.val f g x.val :=
    ⟨upper,lower,idx,xr,existsCode⟩
  let L := relativeModel D S
  let U := t.real D
  let e : FullMap L V := ⟨Subtype.val,(la_inner_l D t.transitive).inj,(la_inner_l D t.transitive).full⟩
  let i := ghHodIncl B
  have eq : ω = e.map v.val.val := hr.1.eq_l D.1
    (image_omega_kp_l e.map e.inj e.full B (ZF.modelsKP D) upper.1)
  have full : Baire_d (pairs C) (e.map v.val.val) (e.map U) := eq ▸ hr
  have up := idx.image_l HZ B i.map i.inj i.full lower.1
  have xx := real_image B i.inj i.full HZ lower upper xr
  obtain ⟨E₀,P₀,code⟩ := existsCode
  obtain ⟨φ,cl,E₁,P₁,test₁,mark₁⟩ := gh_marked_graph_exists B upper up choice xx code
  let ψ := ghTraceReal φ cl
  have actual := (gh_trace_real_truth B C e upper full up test₁.1 xx φ cl).mpr ⟨P₁,test₁,mark₁⟩
  let args : Fin 3 → K.Domain := fun i => [x.val,f,g].get i
  have vr : ∀ j, K.mem (args j) r.val :=
    Fin.cases xr (Fin.cases ((lower.2 f).mpr (fn0_function_l (ZF.modelsKP HZ) idx.fst))
      (Fin.cases ((lower.2 g).mpr (fn0_function_l (ZF.modelsKP HZ) idx.snd)) (fun j => j.elim0)))
  have vs : ∀ j, L.mem ([x.val.val,f.val,g.val].get j) U :=
    Fin.cases xx (Fin.cases ((upper.2 f.val).mpr (fn0_function_l (ZF.modelsKP B) up.fst))
      (Fin.cases ((upper.2 g.val).mpr (fn0_function_l (ZF.modelsKP B) up.snd)) (fun j => j.elim0)))
  have vo : ∀ j, Od_d (M := L) ([x.val.val,f.val,g.val].get j) :=
    Fin.cases (hod_od_l x.val.property) (Fin.cases (hod_od_l f.property)
      (Fin.cases (hod_od_l g.property) (fun j => j.elim0)))
  have base : GhFiniteBasisAt (M := L) U := basis V C count u.woodins hr sub ub t
  obtain ⟨E,er,pass,low,rows⟩ := gh_choose_finite_rows base vs ψ (ghRealQueries ψ) ⟨E₁,test₁.1,actual⟩
  have hits : GhFiniteHits B r.val U E (ghRealQueries ψ) := gh_hits_of_sigma_rows B lower upper base vs vo rows
  obtain ⟨P,test,mark⟩ := (gh_trace_real_truth B C e upper full up er xx φ cl).mp pass
  have sol : GhLowSolution B U v.val f g x.val E P :=
    ⟨gh_code_of_graph_test B C e upper full up cl test,low⟩
  obtain ⟨T,trace⟩ := gh_low_trace B upper lower sol
  have hit : Rt_truth_d T r.val ψ args := by
    apply (gh_finite_real_truth B lower upper trace ψ hits args vr).mpr
    have same : Subtype.val ∘ args = fun j => [x.val.val,f.val,g.val].get j :=
      funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0))))
    rw [same]
    exact pass
  let refl : FullMap K K := ⟨id,fun _ _ h => h,fun a y =>
    ⟨fun h => ⟨y,h,rfl⟩,fun ⟨_,h,eq'⟩ => eq' ▸ h⟩⟩
  have tr : K.MemberSubset T r.val := fun b bh => ((trace b).mp bh).1
  have graph := (gh_trace_real_truth HZ (hod_zfc B) refl lower lower idx tr xr φ cl).mp hit
  exact ⟨f,g,E,P,T,problem,sol,mark,trace,φ,cl,graph⟩

theorem gh_finite_descent_of_map_covers (covers : GhCodeMapCovers) : GhLocalDescent := by
  intro V C count u ω R A S hr sub ub t D HZ d k uk minimum v r real x xr _ out od
  let B := la_model_zf_l S D t.transitive
  let K := hod_model_l B
  have small := gh_count_submodel (V := V) (N := K) count
    (fun a => a.val.val) (fun _ _ h => Subtype.ext (Subtype.ext h))
  obtain ⟨f,g,E,P,T,problem,sol,mark,trace,φ,cl,graph⟩ :=
    gh_finite_trace_ready basis C count u hr sub ub t d k real xr out od
  have cover := covers V C count u.woodins hr sub ub t _ _ _ _ _ problem E P sol mark
    d k uk v.property r.property
  have cert := gh_local_code_of_map_cover B d k problem.2.1 small trace cover
  exact gh_descent_of_trace_graph_in B d k minimum real problem.2.2.1 cl graph cert

include systems

theorem gh_finite_local_descent : GhLocalDescent :=
  gh_finite_descent_of_map_covers basis (gh_code_map_covers_of_systems systems)

include minimum

theorem gh_finite_coded_descent : CodedDescent := by
  intro V C count u ω R A S hr sub ub t D HZ d k uk
  have small := gh_count_submodel (V := V) (N := d.model HZ) count
    (fun a => a.val.val.val) (fun _ _ h => Subtype.ext (Subtype.ext (Subtype.ext h)))
  exact gh_finite_local_descent basis systems V C count u ω R A S hr sub ub t d k uk
    (minimum _ k small uk.woodins)

theorem gh_finite_pointwise : Derives ultimateZFC pointwiseSentence :=
  pointwise_of_coded_descent (gh_finite_coded_descent minimum basis systems)

theorem gh_finite_separation : Derives ultimateZFC (negative traceSentence) :=
  Remark44.separation_derivation (gh_finite_pointwise minimum basis systems)

theorem gh_finite_strict {V : Structure.{v}} (C : V.Models ZFC) (u : Ultimate (ZFC.models_zf_l C))
    {w R Γ S : V.Domain} (real : Baire_d (pairs C) w R) (good : TopGamma (M := V) w R Γ)
    (s : Seed (M := V) Γ R S) :
    (∀ A, V.mem A Γ → V.MemberSubset A R ∧ La_d S A) ∧
      ∃ A, V.MemberSubset A R ∧ La_d S A ∧ ¬ V.mem A Γ ∧
        ¬ UniversalBaire (M := V) w R A :=
  Remark44.strict C u real good s (FirstOrderSemantics.sound_l
    (models_ultimateZFC.mpr ⟨C,u⟩) (gh_finite_pointwise minimum basis systems))

#print axioms gh_finite_trace_ready
#print axioms gh_finite_descent_of_map_covers
#print axioms gh_finite_local_descent
#print axioms gh_finite_coded_descent
#print axioms gh_finite_pointwise
#print axioms gh_finite_separation
#print axioms gh_finite_strict
end UltimateL.Intro.RankMarker
