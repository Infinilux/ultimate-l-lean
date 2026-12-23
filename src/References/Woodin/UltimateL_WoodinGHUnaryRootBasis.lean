import UltimateL_WoodinGHUnaryTraceMatrix
import UltimateL_WoodinGHFixedTest
import UltimateL_WoodinGHVoteRootCoherence

/-! The existential predicate names a whole marked code.  The *only* free
real is x; neither a code for an ordinal nor a generating predicate is named.
Nonemptiness and exact decoding are proved, not premises of the reduction. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

noncomputable def ghUnaryOriginal : Rt_form_m 1 := ghUnaryMatrix (ghTraceReal decode decode_closed)

/-- For each code, even one selected afresh, this is the literal original
root statement. The set generating the decoded structure is existential;
the ordinal definition of x itself uses the pure decoder. -/
theorem gh_unary_original_semantics {w R f g x E : M.Domain}
    (real : Baire_d J w R) (dc : Dc_d J w) (idx : Kc_index_d J w f g)
    (xr : M.mem x R) (sub : M.MemberSubset E R) :
    Rt_truth_d E R ghUnaryOriginal (fun _ => x) ↔
      GhNativeDecoderData (M := M) w R f g x E decode :=
  (gh_unary_matrix_iff Z real idx _).trans
    (gh_trace_native_decoder_iff Z real dc idx xr sub decode decode_closed)

/-- Nonemptiness in the actual generated model, independently of any supplied
initial graph, presentation or reflective trace hypothesis. -/
theorem gh_unary_original_relative {V : Structure.{0}} (C : V.Models ZFC)
    {ω R A S : V.Domain} (real : Baire_d (pairs C) ω R)
    (sub : V.MemberSubset A R) (t : Seed (M := V) A R S) :
    let D := ZFC.models_zf_l C
    let L := relativeModel D S
    let B := la_model_zf_l S D t.transitive
    let K := hod_model_l B
    let HZ := ZFC.models_zf_l (hod_zfc B)
    let U := t.real D
    ∀ {w f g x : K.Domain}, K.IsOmega w → Kc_index_d (kp_pair_l (ZF.modelsKP HZ)) w f g →
      V.mem x.val.val R → Od_d (M := L) x.val →
      ∃ E : L.Domain, L.MemberSubset E U ∧ Rt_truth_d E U ghUnaryOriginal (fun _ => x.val) := by
  intro D L B K HZ U w f g x hw idx out od
  obtain ⟨u,hu⟩ := Wadge.reflect_reals D B (la_inner_l D t.transitive) (r := U) real
  let i := ghHodIncl B
  obtain rfl : u = w.val := hu.1.eq_l B.1 (image_omega_kp_l i.map i.inj i.full HZ (ZF.modelsKP B) hw)
  obtain ⟨E,er,yes⟩ := gh_fixed_relative C real sub t (x := x) hw idx out od
  exact ⟨E,er,(gh_unary_matrix_iff B hu (idx.image_l HZ B i.map i.inj i.full hw) _).mpr yes⟩

/-- Exact one-real-parameter membership class: the bound predicate is not
counted as a real parameter. -/
def GhUnarySigma (R x : M.Domain) (test : M.Domain → Prop) : Prop :=
  ∃ φ : Rt_form_m 2, ∀ r, M.mem r R → (test r ↔
    ∃ D, M.MemberSubset D R ∧ Rt_truth_d D R φ (fun i => [r,x].get i))

def GhUnaryDelta (R x E : M.Domain) : Prop :=
  GhUnarySigma (M := M) R x (fun r => M.mem r E) ∧
  GhUnarySigma (M := M) R x (fun r => ¬ M.mem r E)

theorem gh_unary_sigma_slots {R x f g : M.Domain} {test : M.Domain → Prop}
    (low : GhUnarySigma (M := M) R x test) : GhSigma21 (M := M) R x f g test := by
  obtain ⟨φ,law⟩ := low
  let slots : Fin 2 → Fin 4 := fun i => [0,1].get i
  refine ⟨kc_rt_rename_m φ slots,fun r hr => (law r hr).trans ?_⟩
  have eq : (fun (i : Fin 4) => [r,x,f,g].get i) ∘ slots = (fun i => [r,x].get i) :=
    funext (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))
  simp only [kc_rt_rename_truth_l,eq]
  rfl

theorem gh_unary_delta_slots {R x f g E : M.Domain}
    (low : GhUnaryDelta (M := M) R x E) : GhDelta21 (M := M) R x f g E :=
  ⟨gh_unary_sigma_slots low.1,gh_unary_sigma_slots low.2⟩

/-- Only the *one fixed, inhabited* existential with free parameter x is used. -/
def GhUnaryOriginalBasis : Prop := GhTraced fun {L} _ R =>
  ∀ x, L.mem x R → Od_d x →
    (∃ E, L.MemberSubset E R ∧ Rt_truth_d E R ghUnaryOriginal (fun _ => x)) →
      ∃ E, L.MemberSubset E R ∧ Rt_truth_d E R ghUnaryOriginal (fun _ => x) ∧
        GhUnaryDelta (M := L) R x E

/-- Scales are required only for the one-real-parameter class; positive and
negative members can use different norm ranges and different scales. -/
def GhTracedUnarySigmaScale : Prop := GhTraced fun {L} Z R =>
  ∀ w, Baire_d (kp_pair_l (ZF.modelsKP Z)) w R → ∀ x, L.mem x R → Od_d x →
    ∀ E, L.MemberSubset E R → GhUnarySigma (M := L) R x (fun z => L.mem z E) →
      ∃ δ Q G, L.IsOrdinal δ ∧ L.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) Q w δ ∧
        GhSemiscale Z w R Q G (fun z => L.mem z E)

set_option maxHeartbeats 1800000 in
theorem gh_trace_presentation_of_unary_original_basis (basis : GhUnaryOriginalBasis)
    (scales : GhTracedUnarySigmaScale) (martin : GhTracedSmallMartin) : GhTracePresentation := by
  intro V C cnt pc tr ω R A S hr sub ub t D w r f g x problem θ th
  let L := relativeModel D S
  let B := la_model_zf_l S D t.transitive
  let U := t.real D
  let i := ghHodIncl B
  let W := ZFC.models_zf_l (hod_zfc B)
  let j := la_inner_l D t.transitive
  let e : FullMap L V := ⟨Subtype.val,j.inj,j.full⟩
  obtain ⟨upper,lower,idx,xr,_⟩ := problem
  have eq : ω = e.map w.val := hr.1.eq_l D.1
    (image_omega_kp_l e.map e.inj e.full B (ZF.modelsKP D) upper.1)
  have full : Baire_d (pairs C) (e.map w.val) (e.map U) := eq ▸ hr
  have choice := gh_choice_of_full_reals B C e upper full
  have ui := idx.image_l W B i.map i.inj i.full lower.1
  have xx := real_image B i.inj i.full W lower upper xr
  have od := hod_od_l x.property
  obtain ⟨E,er,yes⟩ := gh_unary_original_relative C hr sub t (x := x) lower.1 idx xx od
  obtain ⟨Y,yr,pass,ds⟩ := basis V C cnt pc tr hr sub ub t x.val xx od ⟨E,er,yes⟩
  have scale := scales V C cnt pc tr hr sub ub t w.val upper x.val xx od
  obtainₛ N,neg := ⟪z ∈ U | z ∉ Y⟫
  obtain ⟨φ,law⟩ := ds.2
  have lowN : GhUnarySigma (M := L) U x.val (fun z => L.mem z N) :=
    ⟨φ,fun z zr => (neg z).trans ((and_iff_right zr).trans (law z zr))⟩
  obtain ⟨δ,Q,G,o,p,sc⟩ := scale Y yr ds.1
  obtain ⟨δ',Q',G',o',p',sc'⟩ := scale N (fun z zn => ((neg z).mp zn).1) lowN
  obtain ⟨P,pt,pos⟩ := gh_semiscale_to_small_tree B upper th choice o p sc
  obtain ⟨Q,qt,dual⟩ := gh_semiscale_to_small_tree B upper th choice o' p' sc'
  have raw := martin V C cnt pc tr hr sub ub t w.val θ upper th Y N yr neg P Q pt qt pos dual
  exact ⟨decode,decode_closed,Y,gh_normalize B upper (gh_trace_ad V C cnt pc tr hr sub ub t)
    (gh_relative_dc C hr sub t _ upper.1) th yr raw,(gh_unary_matrix_iff B upper ui _).mp pass⟩

#print axioms gh_unary_original_semantics
#print axioms gh_unary_original_relative
#print axioms gh_unary_delta_slots
#print axioms gh_trace_presentation_of_unary_original_basis
end UltimateL.Intro.RankMarker
