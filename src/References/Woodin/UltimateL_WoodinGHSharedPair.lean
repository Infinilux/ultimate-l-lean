import UltimateL_WoodinGHTraceStrict
import UltimateL_WoodinNativeCoverDescent
import UltimateL_WoodinLocalAbsolute

/-! What would go wrong with reusing an ambient UB presentation?
A pair in the smaller model need only be sound on its own reals.
All forcing coverage can be checked upstairs. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax Stationary
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Maximality
open UltimateL.Intro.Remark44.Bounded
open UltimateL.Intro.WeakCollapse UltimateL.Intro.WeakCollapse.OrdinaryMeasures

section
variable {K V : Structure.{0}} (k : K.Models ZFC) (C : V.Models ZFC) (i : FullMap K V)
local_alias "D" => ZFC.models_zf_l C
local_alias "W" => ZFC.models_zf_l k
local_alias "I" => pairs k
local_alias "J" => pairs C

/-- Only the alphabet and the trees must be available downstairs.
The signs concern old reals alone. -/
def GhSharedPair (v P U : K.Domain) (E : V.Domain) : Prop :=
  ∃ L Y F T S, K.IsOrdinal L ∧ K.IsCartesianProduct I Y v L ∧ Fseq_space_d I v Y F ∧
    Tree_d F T ∧ Tree_d F S ∧
    (∀ x, Fn0_d v v x →
      (Tp_projection_d J (i.map v) (i.map v) (i.map Y) (i.map F) (i.map T) (i.map x) →
        V.mem (i.map x) E) ∧
      (Tp_projection_d J (i.map v) (i.map v) (i.map Y) (i.map F) (i.map S) (i.map x) →
        ¬ V.mem (i.map x) E)) ∧
    Cr_force_cover_d (M := V) (i.map P) (i.map U) (i.map v)
      (i.map Y) (i.map F) (i.map T) (i.map S)

set_option maxHeartbeats 700000 in
theorem gh_ub_of_shared_pairs (count : ∃ f : Nat → V.Domain, Function.Surjective f)
    {X E : V.Domain} (range : ∀ y, V.mem y X ↔ ∃ x, i.map x = y)
    {v r A : K.Domain} (real : Baire_d I v r)
    (trace : ∀ b, K.mem b A ↔ K.mem b r ∧ V.mem (i.map b) E)
    (shared : ∀ P U, Cond_order_d K P U P → (∃ p, K.mem p P) → GhSharedPair k C i v P U E) :
    UniversalBaire (M := K) v r A := by
  have small := gh_count_submodel count i.map i.inj
  intro X₀ τ l top cont
  by_cases ne : ∃ a, K.mem a X₀
  · obtain ⟨P,U,o⟩ := open_poset W top
    have ord := o.cond W
    obtain ⟨L,Y,F,T,S,_,prod,words,t,s,sign,up⟩ :=
      shared P U ord ⟨X₀,(o.carrier X₀).mpr ⟨top.1.1,ne⟩⟩
    have down := force_cover_down_set_range k C i count range real.1 ord prod words t s up
    obtain ⟨μ,_,unif⟩ := branch_name W o k ne cont real down
    apply gh_residual_of_dense W o k small ne real cont prod words (gh_dense_of_uniform W o small unif)
    intro a b _ br _
    have law := sign b (fn0_of_function_l (ZF.modelsKP W) ((real.2 b).mp br))
    exact ⟨fun h => (trace b).mpr ⟨br,law.1 (Tp_projection_d.image_l W D i.map i.inj i.full prod h)⟩,
      fun h hit => law.2 (Tp_projection_d.image_l W D i.map i.inj i.full prod h) ((trace b).mp hit).2⟩
  · exact empty_baire W v r A l top ne

/-- A non-UB trace singles out one inhabited forcing. In the ambient
model a signed pair works at that forcing, but no pair with even the
weaker old-real signs and the same cover can come from the cut. -/
theorem gh_pair_obstruction (count : ∃ f : Nat → V.Domain, Function.Surjective f)
    {X E R : V.Domain} (range : ∀ y, V.mem y X ↔ ∃ x, i.map x = y)
    {v r A : K.Domain} (real : Baire_d I v r) (upper : Baire_d J (i.map v) R)
    (trace : ∀ b, K.mem b A ↔ K.mem b r ∧ V.mem (i.map b) E)
    (ub : UniversalBaire (M := V) (i.map v) R E)
    (bad : ¬ UniversalBaire (M := K) v r A) :
    ∃ P U, Cond_order_d K P U P ∧ (∃ p, K.mem p P) ∧
      ¬ GhSharedPair k C i v P U E ∧
      ∃ L Y F T S, V.IsOrdinal L ∧ GroundPair D (i.map v) R E L Y F T S ∧
        Cr_force_cover_d (M := V) (i.map P) (i.map U) (i.map v) Y F T S := by
  apply Classical.byContradiction
  intro none
  apply bad
  apply gh_ub_of_shared_pairs k C i count range real trace
  intro P U ord ne
  apply Classical.byContradiction
  intro no
  have up := image_cond_order_l (ZF.modelsKP W) D.1 i.map i.inj i.full ord
  obtain ⟨L,Y,F,T,S,ol,prod,words,t,s,sign,cover⟩ := FMW.top_tree D C upper ub _ _ up
  exact none ⟨P,U,ord,ne,no,L,Y,F,T,S,ol,⟨upper,prod,words,t,s,sign⟩,cover⟩
end

/-- The two trees and their ordinal alphabet may depend on the
forcing. The failure exhibited here is for a single inhabited poset,
the same at both levels. -/
def GhMissingPair : Prop :=
  ∃ (V : Structure.{0}) (C : V.Models ZFC),
    (∃ f : Nat → V.Domain, Function.Surjective f) ∧ Ultimate (ZFC.models_zf_l C) ∧
    ∃ w R A S, Baire_d (pairs C) w R ∧ V.MemberSubset A R ∧
      UniversalBaire (M := V) w R A ∧ ∃ s : Seed (M := V) A R S,
      let D := ZFC.models_zf_l C
      let B := la_model_zf_l S D s.transitive
      let HZ := ZFC.models_zf_l (hod_zfc B)
      ∃ d : RankCut HZ, ∃ k : (d.model HZ).Models ZFC,
      let K := d.model HZ
      Ultimate (ZFC.models_zf_l k) ∧
      ∃ i : FullMap K V, (∀ b, i.map b = b.val.val.val) ∧
      ∃ v r x f g E Q, Baire_d (pairs k) v r ∧ K.mem x r ∧
        GhCodeProblem B (s.real D) v.val r.val f g x.val ∧
        GhLowSolution B (s.real D) v.val f g x.val E Q ∧
        GhMarked B v.val.val (s.real D) f.val g.val Q ∧
        UniversalBaire (M := V) (i.map v) R E.val ∧
        ∃ P U, Cond_order_d K P U P ∧ (∃ p, K.mem p P) ∧
          ¬ GhSharedPair k C i v P U E.val ∧
          ∃ L Y F T S', V.IsOrdinal L ∧ GroundPair D (i.map v) R E.val L Y F T S' ∧
            Cr_force_cover_d (M := V) (i.map P) (i.map U) (i.map v) Y F T S'

set_option maxHeartbeats 2200000 in
theorem gh_missing_pair_of_trace (basis : GhFiniteBasis)
    {N : Structure.{0}} (cm : N.Models ultimateZFC) (tr : N.SatisfiesSentence traceSentence) :
    GhMissingPair := by
  obtain ⟨V,C,eqV,cnt,w,R,A,S,hr,sub,ub,s,d,eqK⟩ := simultaneous N cm
  let D := ZFC.models_zf_l C
  let B := la_model_zf_l S D s.transitive
  let HZ := ZFC.models_zf_l (hod_zfc B)
  let K := d.model HZ
  obtain ⟨_,u⟩ := models_ultimateZFC.mp (eqV.transfer C.1 cm)
  obtain ⟨k,uk⟩ := models_ultimateZFC.mp (eqK.transfer (rank_ext HZ d) cm)
  have inner := relativeHOD_inner D s.transitive
  let i : FullMap K V := {
    map := fun b => b.val.val.val
    inj := fun _ _ e => Subtype.ext (inner.inj e)
    full := fun b y => by
      constructor
      · intro h
        obtain ⟨t,ht,et⟩ := (inner.full b.val y).mp h
        exact ⟨⟨t,v_transitive_l _ d.rank _ b.property _ ht⟩,ht,et⟩
      · rintro ⟨t,ht,rfl⟩
        exact (inner.full b.val _).mpr ⟨t.val,ht,rfl⟩ }
  have range (y) : V.mem y d.X.val.val ↔ ∃ x, i.map x = y := by
    constructor
    · intro h
      obtain ⟨t,ht,et⟩ := (inner.full d.X y).mp h
      exact ⟨⟨t,ht⟩,et⟩
    · rintro ⟨x,rfl⟩
      exact (inner.full d.X _).mpr ⟨x.val,x.property,rfl⟩
  have small := gh_count_submodel cnt i.map i.inj
  have trace := (eqK traceSentence).mp tr
  have minimum : GhMinimumIn k := gh_minimum_in_of_trace k small uk.woodins trace
  have bad : ¬ K.SatisfiesSentence pointwiseSentence :=
    satisfies_negative.mp (FirstOrderSemantics.sound_l
      (withWoodins_iff.mpr ⟨k,uk.woodins,trace⟩) trace_derives_failure)
  obtain ⟨v,r,γ,real,good,x,xr,out,od,miss⟩ := gap_of_failure C s d hr k bad
  obtain ⟨f,g,E,Q,T,problem,sol,mark,read,φ,cl,graph⟩ :=
    gh_finite_trace_ready basis C cnt u hr sub ub s d k real xr out od
  have ts : (hod_model_l B).MemberSubset T r.val := fun b h => ((read b).mp h).1
  let a : K.Domain := ⟨T,v_subset_mem_l _ d.rank r.property ts⟩
  have fail : ¬ UniversalBaire (M := K) v r a := by
    intro yes
    have cert := (localUBAt_iff_cut_ub HZ d (ZFC.models_zf_l k) (a := a)).mpr yes
    have coded := gh_descent_of_trace_graph_in B d k minimum real problem.2.2.1 cl graph cert
    exact miss ((capture_iff_od _ real xr).mp (coded.capture _ _ _ real good xr))
  have eq : w = i.map v := hr.1.eq_l D.1
    (image_omega_kp_l i.map i.inj i.full (ZFC.models_zf_l k) (ZF.modelsKP D) real.1)
  have full : Baire_d (pairs C) (i.map v) R := eq ▸ hr
  have top : UniversalBaire (M := V) (i.map v) R E.val := by
    obtain ⟨w',R',Γ,h',hg,p,S',pair,tc,law⟩ := (satisfies_trace D).mp ((eqV traceSentence).mp tr)
    have ew : w' = w := h'.1.eq_l C.1 hr.1
    subst w'
    have er : R' = R := baire_unique_l (pairs C) C.1 h' hr
    subst R'
    let t : Seed (M := V) Γ R S' := ⟨p,fun z => (pair z).trans or_comm,tc⟩
    have at' := la_transitive_l S' (ZF.models_kpi_l D) t.transitive (t.contains_left D)
      ((hg A).mpr ⟨sub,ub⟩)
    have j := la_inner_l D s.transitive
    have es : V.MemberSubset E.val R := (image_subset_iff_l _ j.inj j.full).mpr sol.1.1
    exact eq ▸ ((hg E.val).mp ((law E.val).mpr ⟨es,Wadge.subsets D s t at' E.val E.property⟩)).2
  exact ⟨V,C,cnt,u,w,R,A,S,hr,sub,ub,s,d,k,uk,i,fun _ => rfl,v,r,x,f,g,E,Q,real,xr,
    problem,sol,mark,top,gh_pair_obstruction k C i cnt range real full
      (A := a) (fun b => read b.val) top fail⟩

theorem gh_separation_of_no_missing_pair (basis : GhFiniteBasis) (no : ¬ GhMissingPair) :
    Derives ultimateZFC (negative traceSentence) := by
  apply FirstOrderSemantics.complete_l (complete_ext (.inl (.zf .extensionality)))
  intro N cm
  exact satisfies_negative.mpr (fun tr => no (gh_missing_pair_of_trace basis cm tr))

#print axioms gh_ub_of_shared_pairs
#print axioms gh_pair_obstruction
#print axioms gh_missing_pair_of_trace
#print axioms gh_separation_of_no_missing_pair
end UltimateL.Intro.RankMarker
