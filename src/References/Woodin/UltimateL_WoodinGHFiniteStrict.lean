import UltimateL_WoodinGHFiniteBasis
import UltimateL_WoodinHODMeasureTrace
import UltimateL_WoodinLocalAbsolute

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

/- A low code has a set trace even without any homogeneity. The theorem
`hod_measure_trace` only uses OD of its argument, not a measure axiom. -/
theorem gh_low_hod_trace {w r f g x : H.Domain} {R E : M.Domain}
    (lower : Baire_d I w r) (upper : Baire_d J w.val R) (er : M.MemberSubset E R)
    (low : GhDelta21 R x.val f.val g.val E) :
    ∃ T : H.Domain, ∀ b, H.mem b T ↔ H.mem b r ∧ M.mem b.val E := by
  have oe := gh_od_of_sigma21 Z upper (hod_od_l x.property) (hod_od_l f.property)
    (hod_od_l g.property) er low.1
  obtain ⟨T,read⟩ := hod_measure_trace Z oe
  let i := ghHodIncl Z
  refine ⟨T,fun b => (read b.val).trans ⟨?_,fun h => ⟨h.2,b.property⟩⟩⟩
  intro h
  have fn := fn0_of_function_l (ZF.modelsKP Z) ((upper.2 b.val).mp (er b.val h.1))
  exact ⟨(lower.2 b).mpr (fn0_function_l (ZF.modelsKP W)
    ((rq_fn_image_l W Z i.map i.inj i.full w w b).mpr fn)),h.1⟩

/-- One literal section, not the UB of the entire trace. The two pairings
are evaluated in HOD, but the final membership test uses the original E. -/
def GhSeedSection (w r f g b B : H.Domain) (E : M.Domain) : Prop :=
  H.mem b r ∧ H.MemberSubset B r ∧ ∀ y, H.mem y r → ∀ a c,
    GhCodePair w f g y f a → GhCodePair w f g a b c → (H.mem y B ↔ M.mem c.val E)

set_option maxHeartbeats 1200000 in
/-- Recover an actual section in the cut and its conditional descent law.
No system, measure, tree or regularity of the full code is supplied. -/
theorem gh_seed_section_of_trace (d : RankCut W) (k : (d.model W).Models ZFC)
    {w r x : (d.model W).Domain} (real : Baire_d (pairs k) w r)
    {f g T : H.Domain} {E : M.Domain} (idx : Kc_index_d I w.val f g)
    (trace : ∀ b, H.mem b T ↔ H.mem b r.val ∧ M.mem b.val E)
    {φ : Formula 1 2} (cl : φ.FreeClosed) (graph : GhTraceGraph W w.val r.val f g x.val T φ) :
    ∃ (b : H.Domain) (B : (d.model W).Domain), GhSeedSection Z w.val r.val f g b B.val E ∧
      (GhMinimumIn k → UniversalBaire (M := d.model W) w r B →
        CodedWitness W d (ZFC.models_zf_l k) w r x) := by
  let D := ZFC.models_zf_l k
  have up := cut_baire_up W d D real
  let e : FullMap H H := ⟨id,fun _ _ h => h,fun a y =>
    ⟨fun h => ⟨y,h,rfl⟩,fun ⟨_,h,eq⟩ => eq ▸ h⟩⟩
  obtain ⟨P,test,mark⟩ := graph
  have choice := gh_choice_of_full_reals W (hod_zfc Z) e up up
  obtain ⟨_,read,Y,F,A,S,wf,edge,sub,seed,law,sy,ready⟩ :=
    gh_code_of_graph_test W (hod_zfc Z) e up up idx cl test
  obtain ⟨a,pa,tc⟩ := seed
  have ay := wf.transitive S sy a tc.2.1
  have all := wf.transitive r.val (wf.transitive a ay r.val ((pa r.val).mpr (.inr rfl)))
  obtain ⟨b,br,ba⟩ := wf.onto A (wf.transitive a ay A ((pa A).mpr (.inl rfl)))
  let B : (d.model W).Domain := ⟨A,v_subset_mem_l I d.rank r.property sub⟩
  refine ⟨b,B,⟨br,sub,?_⟩,?_⟩
  · intro y yr u c yu uc
    have ur := (up.2 u).mpr (fn0_function_l (ZF.modelsKP W) yu.1)
    have cr := (up.2 c).mpr (fn0_function_l (ZF.modelsKP W) uc.1)
    refine (gh_marked_reads_real W up choice all wf edge mark yr yu ba).symm.trans ?_
    rw [read]
    constructor
    · rintro ⟨_,_,z,uz,zt⟩
      obtain rfl := gh_pair_unique W idx yu.1
        (fn0_of_function_l (ZF.modelsKP W) ((up.2 b).mp br)) uz uc
      exact ((trace _).mp zt).2
    · exact fun ce => ⟨ur,br,c,uc,(trace c).mpr ⟨cr,ce⟩⟩
  · intro minimum ub
    have cert := (localUBAt_iff_cut_ub W d D (w := w) (r := r) (a := B)).mpr ub
    refine gh_coded_witness W d D (B := A) (T := S) (f := F) real sub cert ⟨a,pa,tc⟩
      (fn0_function_l (ZF.modelsKP W) wf.function) wf.onto wf.transitive sy ready law ?_
    intro b' r' t eb er _ s
    obtain rfl : r' = r := Subtype.ext er
    have eq : b' = B := Subtype.ext eb
    subst b'
    exact minimum real (fun z hz => sub z.val hz) ub s

variable (minimum : GhUBMinimum) (basis : GhFiniteBasis) (systems : GhCodeSystems)
include basis

set_option maxHeartbeats 2400000 in
theorem gh_finite_hod_graph {V : Structure.{0}} (C : V.Models ZFC)
    (count : ∃ h : Nat → V.Domain, Function.Surjective h) (pc : Wd_proper_d (pairs C))
    {ω R A S} (hr : Baire_d (pairs C) ω R) (sub : V.MemberSubset A R)
    (ub : UniversalBaire (M := V) ω R A) (t : Seed (M := V) A R S) :
    let D := ZFC.models_zf_l C
    let B := la_model_zf_l S D t.transitive
    let K := hod_model_l B
    let HZ := ZFC.models_zf_l (hod_zfc B)
    ∀ (d : RankCut HZ) (k : (d.model HZ).Models ZFC) (v r : (d.model HZ).Domain),
      Baire_d (pairs k) v r → ∀ x, (d.model HZ).mem x r → V.mem x.val.val.val R →
      Od_d (M := relativeModel D S) x.val.val →
      ∃ f g E P T, GhCodeProblem B (t.real D) v.val r.val f g x.val ∧
        GhLowSolution B (t.real D) v.val f g x.val E P ∧ GhMarked B v.val.val (t.real D) f.val g.val P ∧
        (∀ b, K.mem b T ↔ K.mem b r.val ∧ (relativeModel D S).mem b.val E) ∧
        ∃ φ : Formula 1 2, φ.FreeClosed ∧ GhTraceGraph HZ v.val r.val f g x.val T φ := by
  intro D B K HZ d k v r real x xr out od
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
  have base : GhFiniteBasisAt (M := L) U := basis V C count pc hr sub ub t
  obtain ⟨E,er,pass,low,rows⟩ := gh_choose_finite_rows base vs ψ (ghRealQueries ψ) ⟨E₁,test₁.1,actual⟩
  have hits : GhFiniteHits B r.val U E (ghRealQueries ψ) := gh_hits_of_sigma_rows B lower upper base vs vo rows
  obtain ⟨P,test,mark⟩ := (gh_trace_real_truth B C e upper full up er xx φ cl).mp pass
  have sol : GhLowSolution B U v.val f g x.val E P :=
    ⟨gh_code_of_graph_test B C e upper full up cl test,low⟩
  obtain ⟨T,trace⟩ := gh_low_hod_trace B (x := x.val) (f := f) (g := g) lower upper er low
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

include systems

set_option maxHeartbeats 1400000 in
theorem gh_finite_local_descent : GhLocalDescent := by
  intro V C count u ω R A S hr sub ub t D HZ d k uk minimum v r real x xr _ out od
  let B := la_model_zf_l S D t.transitive
  let K := hod_model_l B
  have small := gh_count_submodel (V := V) (N := K) count
    (fun a => a.val.val) (fun _ _ h => Subtype.ext (Subtype.ext h))
  obtain ⟨f,g,E,P,T,problem,sol,mark,trace,φ,cl,graph⟩ :=
    gh_finite_hod_graph basis C count u.woodins hr sub ub t d k v r real x xr out od
  have presentations := systems V C count u.woodins hr sub ub t _ _ _ _ _ problem E P sol mark
    d k uk v.property r.property
  obtain ⟨T',read,cert⟩ := gh_local_code_of_systems B d k real small presentations
  have eq : T' = T := HZ.1.eq_of_same_members _ _ (fun a => (read a).trans (trace a).symm)
  subst T'
  exact gh_descent_of_trace_graph_in B d k minimum real problem.2.2.1 cl graph cert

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

#print axioms gh_finite_local_descent
#print axioms gh_finite_coded_descent
#print axioms gh_finite_pointwise
#print axioms gh_finite_separation
#print axioms gh_finite_strict
end UltimateL.Intro.RankMarker
