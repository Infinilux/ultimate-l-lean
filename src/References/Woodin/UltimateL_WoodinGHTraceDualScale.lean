import UltimateL_WoodinGHSuslinNarrow
import UltimateL_WoodinGHTraceScope
import UltimateL_WoodinGHSemiscale

/-! Localize the Woodin basis, scale and Martin steps to the actual
relative model of a reflected counterexample. The scale may take arbitrarily
large ordinal values, need not be OD, and the two alphabets need not coincide.
The three input principles at the end are hypotheses, not new axioms. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded Pmax InnerModel.Relative
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R θ E : M.Domain}

/-- Membership-only semiscales for the definability class, given three real
parameters. No ordinal, seed or set-of-reals parameter is passed. -/
def GhLocalSigmaScale (w R x f g : M.Domain) : Prop :=
  ∀ E, M.MemberSubset E R → GhSigma21 R x f g (fun z => M.mem z E) →
    ∃ δ Q G, M.IsOrdinal δ ∧ M.IsCartesianProduct J Q w δ ∧
      GhSemiscale Z w R Q G (fun z => M.mem z E)

/-- The forward direction of Martin 7.5, with source trees
already on alphabets below Theta. The two representations may have
different alphabets. The output is raw, not a normalized uniform table. -/
def GhLocalSmallMartin (w R θ : M.Domain) : Prop :=
  ∀ E B, M.MemberSubset E R → (∀ z, M.mem z B ↔ M.mem z R ∧ ¬ M.mem z E) →
    ∀ P Q, M.mem P θ → M.mem Q θ →
      GhOrdinaryProjection Z w P E → GhOrdinaryProjection Z w Q B →
        GhRawHom Z w θ E

theorem gh_semiscale_to_small_tree (real : Baire_d J w R) (th : Theta J R θ)
    (choice : Rcc_d J w R) {δ Q G : M.Domain} (ord : M.IsOrdinal δ)
    (pair : M.IsCartesianProduct J Q w δ) (sc : GhSemiscale Z w R Q G (fun z => M.mem z E)) :
    ∃ κ, M.mem κ θ ∧ GhOrdinaryProjection Z w κ E := by
  obtain ⟨H,hs⟩ := ZF.fseq_space_exists_l J Z real.1 Q
  obtain ⟨T,tr,read⟩ := gh_norm_tree Z H G
  apply gh_small_suslin_projection Z real th ord
  exact ⟨Q,H,T,pair,hs,tr,fun x _ => gh_norm_tree_projection Z real choice hs sc read x⟩

theorem gh_small_dual_trees_of_low {x f g : M.Domain} (real : Baire_d J w R)
    (th : Theta J R θ) (choice : Rcc_d J w R) (er : M.MemberSubset E R)
    (small : GhDelta21 R x f g E) (scales : GhLocalSigmaScale Z w R x f g) :
    ∃ B P Q, (∀ z, M.mem z B ↔ M.mem z R ∧ ¬ M.mem z E) ∧ M.mem P θ ∧ M.mem Q θ ∧
      GhOrdinaryProjection Z w P E ∧ GhOrdinaryProjection Z w Q B := by
  obtainₛ B,neg := ⟪z ∈ R | z ∉ E⟫
  obtain ⟨φ,law⟩ := small.2
  have lowB : GhSigma21 R x f g (fun z => M.mem z B) :=
    ⟨φ,fun z zr => (neg z).trans ((and_iff_right zr).trans (law z zr))⟩
  obtain ⟨δ,D,G,o,p,sc⟩ := scales E er small.1
  obtain ⟨ε,L,K',o',p',sc'⟩ := scales B (fun z zb => ((neg z).mp zb).1) lowB
  obtain ⟨P,pt,pos⟩ := gh_semiscale_to_small_tree Z real th choice o p sc
  obtain ⟨Q,qt,dual⟩ := gh_semiscale_to_small_tree Z real th choice o' p' sc'
  exact ⟨B,P,Q,neg,pt,qt,pos,dual⟩

/-- All three imported principles are needed only in traced UB-generated
models, and only for real parameters already in their HOD. -/
def GhTracedRealLow : Prop := GhTraced fun {L} _ R =>
  ∀ x f g, (∀ i : Fin 3, L.mem ([x,f,g].get i) R ∧ Od_d ([x,f,g].get i)) →
    ∀ (φ : Formula 1 2) (cl : φ.FreeClosed),
      (∃ E, L.MemberSubset E R ∧
        Rt_truth_d E R (ghTraceReal φ cl) (fun i => [x,f,g].get i)) →
      ∃ E, L.MemberSubset E R ∧
        Rt_truth_d E R (ghTraceReal φ cl) (fun i => [x,f,g].get i) ∧ GhDelta21 R x f g E

def GhTracedSigmaScale : Prop := GhTraced fun {L} Z R =>
  ∀ w, Baire_d (kp_pair_l (ZF.modelsKP Z)) w R → ∀ x f g,
    (∀ i : Fin 3, L.mem ([x,f,g].get i) R ∧ Od_d ([x,f,g].get i)) →
      GhLocalSigmaScale Z w R x f g

def GhTracedSmallMartin : Prop := GhTraced fun Z R =>
  ∀ w θ, Baire_d (kp_pair_l (ZF.modelsKP Z)) w R →
    Theta (kp_pair_l (ZF.modelsKP Z)) R θ → GhLocalSmallMartin Z w R θ

theorem gh_traced_low_of_real_basis (basis : GhRealBasisPrinciple) : GhTracedRealLow := by
  intro V C cnt pc _ ω R A S real sub ub seed D x f g vr φ cl nonempty
  exact basis V C cnt pc real sub ub seed (ghTraceReal φ cl) x f g (fun i => (vr i).1) nonempty

set_option maxHeartbeats 1800000 in
theorem gh_trace_presentation_of_low_scales_martin (basis : GhTracedRealLow)
    (scales : GhTracedSigmaScale) (martin : GhTracedSmallMartin) : GhTracePresentation := by
  intro V C cnt pc tr ω R A S hr sub ub t D w r f g x problem θ th
  let L := relativeModel D S
  let B := la_model_zf_l S D t.transitive
  let U := t.real D
  let i := ghHodIncl B
  let W := ZFC.models_zf_l (hod_zfc B)
  let j := la_inner_l D t.transitive
  let e : FullMap L V := ⟨Subtype.val,j.inj,j.full⟩
  obtain ⟨upper,lower,idx,xr,E,P,code⟩ := problem
  have eq : ω = e.map w.val := hr.1.eq_l D.1
    (image_omega_kp_l e.map e.inj e.full B (ZF.modelsKP D) upper.1)
  have full : Baire_d (pairs C) (e.map w.val) (e.map U) := eq ▸ hr
  have choice := gh_choice_of_full_reals B C e upper full
  have ui := idx.image_l W B i.map i.inj i.full lower.1
  have xx := real_image B i.inj i.full W lower upper xr
  have vs : ∀ k : Fin 3, L.mem ([x.val,f.val,g.val].get k) U :=
    Fin.cases xx (Fin.cases ((upper.2 f.val).mpr (fn0_function_l (ZF.modelsKP B) ui.fst))
      (Fin.cases ((upper.2 g.val).mpr (fn0_function_l (ZF.modelsKP B) ui.snd)) (fun z => z.elim0)))
  have vo : ∀ k : Fin 3, Od_d (M := L) ([x.val,f.val,g.val].get k) :=
    Fin.cases (hod_od_l x.property) (Fin.cases (hod_od_l f.property)
      (Fin.cases (hod_od_l g.property) (fun z => z.elim0)))
  obtain ⟨φ,cl,E₀,P₀,test,mark⟩ := gh_marked_graph_exists B upper ui choice xx code
  have v := fun k => And.intro (vs k) (vo k)
  have truth := (gh_trace_real_truth B C e upper full ui test.1 xx φ cl).mpr ⟨P₀,test,mark⟩
  obtain ⟨Y,yr,sol,low⟩ := basis V C cnt pc tr hr sub ub t x.val f.val g.val v φ cl ⟨E₀,test.1,truth⟩
  have scale := scales V C cnt pc tr hr sub ub t w.val upper x.val f.val g.val v
  obtain ⟨N,P',Q',neg,pt,qt,pos,dual⟩ := gh_small_dual_trees_of_low B upper th choice yr low scale
  have raw := martin V C cnt pc tr hr sub ub t w.val θ upper th Y N yr neg P' Q' pt qt pos dual
  exact ⟨φ,cl,Y,gh_normalize B upper (gh_trace_ad V C cnt pc tr hr sub ub t)
    (gh_relative_dc C hr sub t _ upper.1) th yr raw,sol⟩

/-- This route concludes the separation used by Poveda from the three
explicit descriptive-set-theoretic inputs in the traced models. -/
theorem gh_trace_separation_of_low_scales_martin (basis : GhTracedRealLow)
    (scales : GhTracedSigmaScale) (martin : GhTracedSmallMartin) :
    Derives ultimateZFC (negative traceSentence) :=
  gh_trace_separation_of_presentation (gh_trace_presentation_of_low_scales_martin basis scales martin)

#print axioms gh_trace_separation_of_low_scales_martin
#print axioms gh_semiscale_to_small_tree
#print axioms gh_small_dual_trees_of_low
#print axioms gh_traced_low_of_real_basis
#print axioms gh_trace_presentation_of_low_scales_martin
end UltimateL.Intro.RankMarker
