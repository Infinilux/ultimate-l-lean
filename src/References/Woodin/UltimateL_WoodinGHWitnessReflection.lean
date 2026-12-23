import UltimateL_WoodinGHFixedTest

/-! A single existential test of the UB predicate. No trace of the upper
witness is prescribed. The witness in the rank cut can be chosen afresh. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Maximality
open UltimateL.Intro.Remark44.Bounded
open UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "H" => hod_model_l Z
local_alias "W" => ZFC.models_zf_l (hod_zfc Z)
local_alias "I" => kp_pair_l (ZF.modelsKP W)

def GhFixedWitness (ω R x f g : M.Domain) (allowed : M.Domain → Prop := fun _ => True) : Prop :=
  ∃ E, allowed E ∧ M.MemberSubset E R ∧ UniversalBaire (M := M) ω R E ∧
    Rt_truth_d E R (ghTraceReal decode decode_closed) (fun j => [x,f,g].get j)

variable (d : RankCut W)
local_alias "K" => d.model W
variable (k : K.Models ZFC)
local_alias "D" => ZFC.models_zf_l k

set_option maxHeartbeats 1600000 in
theorem gh_fixed_cut_descent (minimum : GhMinimumIn k)
    {v r x f g : K.Domain} (real : Baire_d (pairs k) v r) (xr : K.mem x r)
    (idx : Kc_index_d (pairs k) v f g) (hit : GhFixedWitness (M := K) v r x f g) :
    CodedWitness W d D v r x := by
  let e : FullMap K H :=
    ⟨Subtype.val,fun _ _ h => Subtype.ext h,rank_inclusion (v_transitive_l I d.rank) d.ne⟩
  have lower := cut_baire_up W d D real
  have up := idx.image_l D W e.map e.inj e.full real.1
  obtain ⟨E,_,er,ub,pass⟩ := hit
  have sub : H.MemberSubset E.val r.val := (image_subset_iff_l _ e.inj e.full).mpr er
  have moved := (rt_truth_of_full_real_set e (A := E) (R := r)
    (ghTraceReal decode decode_closed) (fun j => [x,f,g].get j)).mp pass
  have eq : e.map ∘ (fun j => [x,f,g].get j) = fun j => [x.val,f.val,g.val].get j :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0))))
  have passed := (congrArg (Rt_truth_d (M := H) E.val r.val
    (ghTraceReal decode decode_closed)) eq).mp moved
  let refl : FullMap H H := ⟨id,fun _ _ h => h,fun a y =>
    ⟨fun h => ⟨y,h,rfl⟩,fun ⟨_,h,eq'⟩ => eq' ▸ h⟩⟩
  have graph := (gh_trace_real_truth W (hod_zfc Z) refl lower lower up sub
    (x := x.val) xr decode decode_closed).mp passed
  exact gh_descent_of_trace_graph_in Z d k minimum real up decode_closed graph
    ((localUBAt_iff_cut_ub W d D (a := E)).mpr ub)

/-- The two models agree on all sentences. At one common real the upper
model passes the fixed existential test using witnesses from L(A,R)
for every valid pair of indices
from the cut, while the cut fails it for every such pair. -/
def GhFixedDisagreement : Prop :=
  ∃ (V : Structure.{0}) (C : V.Models ZFC),
    (∃ h : Nat → V.Domain, Function.Surjective h) ∧ Ultimate (ZFC.models_zf_l C) ∧
    ∃ w R A S, Baire_d (pairs C) w R ∧ V.MemberSubset A R ∧ UniversalBaire (M := V) w R A ∧
    ∃ s : Seed (M := V) A R S,
      let HZ := ZFC.models_zf_l (relativeHOD_zfc (ZFC.models_zf_l C) s.transitive)
      ∃ d : RankCut HZ, ∃ k : (d.model HZ).Models ZFC,
        Equiv V (d.model HZ) ∧ Ultimate (ZFC.models_zf_l k) ∧
        ∃ v r x, Baire_d (pairs k) v r ∧ (d.model HZ).mem x r ∧ V.mem x.val.val.val R ∧
          ∀ f g, Kc_index_d (pairs k) v f g →
            GhFixedWitness (M := V) w R x.val.val.val f.val.val.val g.val.val.val (La_d S) ∧
            ¬ GhFixedWitness (M := d.model HZ) v r x f g

set_option maxHeartbeats 2400000 in
theorem gh_fixed_disagreement_of_trace
    {N : Structure.{0}} (cm : N.Models ultimateZFC) (tr : N.SatisfiesSentence traceSentence) :
    GhFixedDisagreement := by
  obtain ⟨V,C,eqV,cnt,w,R,A,S,hr,sub,ub,s,d,eqK⟩ := simultaneous N cm
  let D := ZFC.models_zf_l C
  let B := la_model_zf_l S D s.transitive
  let HZ := ZFC.models_zf_l (hod_zfc B)
  let K := d.model HZ
  obtain ⟨_,u⟩ := models_ultimateZFC.mp (eqV.transfer C.1 cm)
  obtain ⟨k,uk⟩ := models_ultimateZFC.mp (eqK.transfer (rank_ext HZ d) cm)
  have small := gh_count_submodel (V := V) (N := K) cnt
    (fun a => a.val.val.val) (fun _ _ h => Subtype.ext (Subtype.ext (Subtype.ext h)))
  have trace := (eqK traceSentence).mp tr
  have minimum : GhMinimumIn k := gh_minimum_in_of_trace k small uk.woodins trace
  have bad : ¬ K.SatisfiesSentence pointwiseSentence :=
    satisfies_negative.mp (FirstOrderSemantics.sound_l
      (withWoodins_iff.mpr ⟨k,uk.woodins,trace⟩) trace_derives_failure)
  obtain ⟨v,r,γ,real,good,x,xr,out,od,miss⟩ := gap_of_failure C s d hr k bad
  refine ⟨V,C,cnt,u,w,R,A,S,hr,sub,ub,s,d,k,fun φ => (eqV φ).symm.trans (eqK φ),
    uk,v,r,x,real,xr,out,?_⟩
  intro f g idx
  constructor
  case right =>
    intro hit
    have coded := gh_fixed_cut_descent B d k minimum real xr idx hit
    exact miss ((capture_iff_od _ real xr).mp (coded.capture _ _ _ real good xr))
  let inc : FullMap K (hod_model_l B) := ⟨Subtype.val,fun _ _ h => Subtype.ext h,
    rank_inclusion (v_transitive_l _ d.rank) d.ne⟩
  have up := idx.image_l (ZFC.models_zf_l k) HZ inc.map inc.inj inc.full real.1
  have lower := cut_baire_up HZ d (ZFC.models_zf_l k) real
  obtain ⟨E,er,pass⟩ := gh_fixed_relative C hr sub s (x := x.val) lower.1 up out od
  let L := relativeModel D S
  have j := la_inner_l D s.transitive
  let e : FullMap L V := ⟨Subtype.val,j.inj,j.full⟩
  have es : V.MemberSubset E.val R := (image_subset_iff_l _ j.inj j.full).mpr er
  have top : UniversalBaire (M := V) w R E.val := by
    obtain ⟨w',R',Γ,h',hg,p,S',pair,tc,law⟩ := (satisfies_trace D).mp ((eqV traceSentence).mp tr)
    have ew : w' = w := h'.1.eq_l C.1 hr.1
    subst w'
    have er : R' = R := baire_unique_l (pairs C) C.1 h' hr
    subst R'
    let t : Seed (M := V) Γ R S' := ⟨p,fun z => (pair z).trans or_comm,tc⟩
    have at' := la_transitive_l S' (ZF.models_kpi_l D) t.transitive (t.contains_left D)
      ((hg A).mpr ⟨sub,ub⟩)
    exact ((hg E.val).mp ((law E.val).mpr ⟨es,Wadge.subsets D s t at' E.val E.property⟩)).2
  refine ⟨E.val,E.property,es,top,?_⟩
  let args : Fin 3 → L.Domain := fun i => [x.val.val,f.val.val,g.val.val].get i
  have moved := (rt_truth_of_full_real_set e (A := E) (R := s.real D)
    (ghTraceReal decode decode_closed) args).mp pass
  have eq : e.map ∘ args = fun i => [x.val.val.val,f.val.val.val,g.val.val.val].get i :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))
  exact (congrArg (Rt_truth_d (M := V) E.val R (ghTraceReal decode decode_closed)) eq).mp moved

theorem gh_separation_of_fixed_agreement (agree : ¬ GhFixedDisagreement) :
    Derives ultimateZFC (negative traceSentence) := by
  apply FirstOrderSemantics.complete_l (complete_ext (.inl (.zf .extensionality)))
  intro N cm
  exact satisfies_negative.mpr (fun tr => agree (gh_fixed_disagreement_of_trace cm tr))

universe v

theorem gh_strict_of_fixed_agreement (agree : ¬ GhFixedDisagreement)
    {V : Structure.{v}} (C : V.Models ZFC) (u : Ultimate (ZFC.models_zf_l C))
    {w R Γ S : V.Domain} (real : Baire_d (pairs C) w R) (good : TopGamma (M := V) w R Γ)
    (s : Seed (M := V) Γ R S) :
    (∀ A, V.mem A Γ → V.MemberSubset A R ∧ La_d S A) ∧
      ∃ A, V.MemberSubset A R ∧ La_d S A ∧ ¬ V.mem A Γ ∧
        ¬ UniversalBaire (M := V) w R A := by
  let Z := ZFC.models_zf_l C
  refine ⟨fun A h => ⟨((good A).mp h).1,
    la_transitive_l S (ZF.models_kpi_l Z) s.transitive (s.contains_left Z) h⟩,?_⟩
  apply Classical.byContradiction
  intro no
  have fail := FirstOrderSemantics.sound_l (models_ultimateZFC.mpr ⟨C,u⟩)
    (gh_separation_of_fixed_agreement agree)
  apply satisfies_negative.mp fail
  apply (satisfies_trace Z).mpr
  refine ⟨w,R,Γ,real,good,?_⟩
  apply (trace_iff_queries Z real good s).mpr
  refine (all_iff Z real good s (UniversalBaire (M := V) w R)).mpr ?_
  intro A sub la
  exact Classical.byContradiction fun bad =>
    no ⟨A,sub,la,fun h => bad ((good _).mp h).2,bad⟩

#print axioms gh_strict_of_fixed_agreement
#print axioms gh_fixed_cut_descent
#print axioms gh_fixed_disagreement_of_trace
#print axioms gh_separation_of_fixed_agreement
end UltimateL.Intro.RankMarker
