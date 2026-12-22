import UltimateL_WoodinGHCofinalPartition
import UltimateL_WoodinGHTraceHeight
import UltimateL_WoodinGHTraceSelection

/-! Separation can now use a single presentation of the trace
test. The earlier route through low definability and a finite basis
is retained with its original hypotheses. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)

open Pmax InnerModel.Relative UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse

def GhTraceBasis : Prop := GhTraced fun {L} _ R => GhFiniteBasisAt (M := L) R

def GhTraceCodes : Prop := GhTraced fun Z R =>
  ∀ ω θ, Baire_d (kp_pair_l (ZF.modelsKP Z)) ω R →
    Theta (kp_pair_l (ZF.modelsKP Z)) R θ → GhCodesBelow Z ω R θ

def GhTracePositive : Prop := GhTraced fun Z R =>
  ∀ w r f g x, GhCodeProblem Z R w r f g x →
    ∀ E P, GhLowSolution Z R w f g x E P → GhMarked Z w.val R f.val g.val P →
    ∀ θ, Theta (kp_pair_l (ZF.modelsKP Z)) R θ → GhPositiveBelow Z w.val θ E

/- Use the reflected trace both in the ambient model (for AD
and the height bound) and in the rank segment (for descent).
The finite-row argument is localized from GHFiniteStrict. -/
set_option maxHeartbeats 3200000 in
theorem gh_trace_separation_by_selection
    (source : (GhTraceBasis ∧ GhTracePositive) ∨ GhTracePresentation) : Derives ultimateZFC (negative traceSentence) := by
  apply FirstOrderSemantics.complete_l (complete_ext (.inl (.zf .extensionality)))
  intro A cm
  apply satisfies_negative.mpr
  intro tr
  obtain ⟨V,C,eqV,count,ω,R,A₀,S,hr,sub,ub,t,d,eqK⟩ := simultaneous A cm
  let D := ZFC.models_zf_l C
  let HZ := ZFC.models_zf_l (relativeHOD_zfc D t.transitive)
  let K₀ := d.model HZ
  obtain ⟨_,u⟩ := models_ultimateZFC.mp (eqV.transfer C.1 cm)
  obtain ⟨k,uk⟩ := models_ultimateZFC.mp (eqK.transfer (rank_ext HZ d) cm)
  have small := gh_count_submodel (V := V) (N := K₀) count
    (fun a => a.val.val.val) (fun _ _ h => Subtype.ext (Subtype.ext (Subtype.ext h)))
  have trace := (eqK traceSentence).mp tr
  have minimum : GhMinimumIn k := gh_minimum_in_of_trace k small uk.woodins trace
  have bad : ¬ K₀.SatisfiesSentence pointwiseSentence :=
    satisfies_negative.mp (FirstOrderSemantics.sound_l
      (withWoodins_iff.mpr ⟨k,uk.woodins,trace⟩) trace_derives_failure)
  obtain ⟨v,r,g,real,good,x,xr,out,od,miss⟩ := gap_of_failure C t d hr k bad
  apply miss
  apply (capture_iff_od _ real xr).mp
  by_cases con : L_d (M := K₀) x
  · exact capture_constructible _ good con
  have ambient := (eqV traceSentence).mp tr
  suffices CodedWitness HZ d (ZFC.models_zf_l k) v r x from this.capture _ _ _ real good xr
  let B := la_model_zf_l S D t.transitive
  let K := hod_model_l B
  have countH := gh_count_submodel (V := V) (N := K) count
    (fun a => a.val.val) (fun _ _ h => Subtype.ext (Subtype.ext h))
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
  obtain ⟨θ,th⟩ := theta_exists B U
  have height := gh_trace_height V C count u.woodins ambient hr sub ub t v.val θ upper th
  have ad := gh_trace_ad V C count u.woodins ambient hr sub ub t
  have weak := gh_cofinal_weak B upper ad th
  have selected : ∃ (φ : Formula 1 2) (cl : φ.FreeClosed),
      GhHitsConclusion B r.val v.val.val U θ (ghTraceReal φ cl) (fun j => [x.val.val,f.val,g.val].get j) := by
    rcases source with ⟨basis,pos⟩|find
    · obtain ⟨E₀,P₀,code⟩ := existsCode
      obtain ⟨φ,cl,E₁,P₁,test₁,mark₁⟩ := gh_marked_graph_exists B upper up choice xx code
      let ψ := ghTraceReal φ cl
      have actual := (gh_trace_real_truth B C e upper full up test₁.1 xx φ cl).mpr ⟨P₁,test₁,mark₁⟩
      have base : GhFiniteBasisAt (M := L) U := basis V C count u.woodins ambient hr sub ub t
      obtain ⟨E,er,pass,low,rows⟩ := gh_choose_finite_rows base vs ψ (ghRealQueries ψ) ⟨E₁,test₁.1,actual⟩
      have hits : GhFiniteHits B r.val U E (ghRealQueries ψ) := gh_hits_of_sigma_rows B lower upper base vs vo rows
      obtain ⟨P,test,mark⟩ := (gh_trace_real_truth B C e upper full up er xx φ cl).mp pass
      have sol : GhLowSolution B U v.val f g x.val E P :=
        ⟨gh_code_of_graph_test B C e upper full up cl test,low⟩
      have positive := pos V C count u.woodins ambient hr sub ub t _ _ _ _ _ problem E P sol mark θ th
      exact ⟨φ,cl,E,er,pass,positive,hits⟩
    · obtain ⟨φ,cl,Y,pres,yes⟩ := find V C count u.woodins ambient hr sub ub t _ _ _ _ _ problem θ th
      exact ⟨φ,cl,gh_traced_selection V C count u.woodins ambient hr sub ub t v.val r.val lower upper
        x.val.val f.val g.val vs vo θ th (ghTraceReal φ cl) Y pres yes⟩
  obtain ⟨φ,cl,E,_,pass,positive,hits⟩ := selected
  let ψ := ghTraceReal φ cl
  have presentations := gh_negative_of_positive B d k lower.1 uk.woodins th.1 height
    (gh_relative_dc C hr sub t _ upper.1) upper.1 weak positive
  obtain ⟨T,trace,cert⟩ := gh_local_code_of_systems B d k real countH presentations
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
  exact gh_descent_of_trace_graph_in B d k minimum real idx cl graph cert

theorem gh_trace_separation_of_presentation (find : GhTracePresentation) :
    Derives ultimateZFC (negative traceSentence) :=
  gh_trace_separation_by_selection (.inr find)

theorem gh_trace_separation_of_positive (basis : GhTraceBasis)
    (pos : GhTracePositive) : Derives ultimateZFC (negative traceSentence) :=
  gh_trace_separation_by_selection (.inl ⟨basis,pos⟩)

theorem gh_trace_separation_of_codes (basis : GhTraceBasis) (_codes : GhTraceCodes)
    (pos : GhTracePositive) : Derives ultimateZFC (negative traceSentence) :=
  gh_trace_separation_of_positive basis pos

#print axioms gh_trace_separation_of_codes
#print axioms gh_trace_separation_of_positive
#print axioms gh_trace_separation_by_selection
#print axioms gh_trace_separation_of_presentation
end UltimateL.Intro.RankMarker
