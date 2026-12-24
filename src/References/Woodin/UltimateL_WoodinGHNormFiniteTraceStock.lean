import UltimateL_WoodinGHNormPredecessorNames
import YesMetaZFC.SetTheory.Card.FiniteChoice

/-! The entire *internal* finite-word space on any object of the Jensen
successor belongs to that same successor. The common bound is an actual
rudimentary family of fibers. Only finite preimages are chosen in ambient
ZF and each preimage sequence belongs to the fixed predecessor V. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "K₁" => ZF.models_kpi_l Z
set_option maxHeartbeats 1100000

private set_predicate TraceOut / traceOut_m (w A V F p s) in M :=
  ⟪∃ i ∈ w, ∃ a ∈ A, kpair0_sat_l(p,i,a) ∧ ∃ v ∈ V, rd_entry0_sat_l(i,v,s) ∧ rd_entry0_sat_l(v,a,F)⟫
private set_predicate TraceRow / traceRow_m (w A V F P t) in M :=
  ⟪∃ p ∈ P, ∃ s ∈ V, kpair0_sat_l(t,p,s) ∧ TraceOut(w,A,V,F,p,s)⟫
private theorem row_delta {d} (w A V F P t : Term d) : (traceRow_m w A V F P t).IsDelta0 :=
  .existsMem _ <| .existsMem _ <| .conj (kpair0_delta_l ..) <| .existsMem _ <| .existsMem _ <|
    .conj (kpair0_delta_l ..) <| .existsMem _ <| .conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)
private set_predicate Choose / choose_m (A F f i v) in M :=
  ⟪∃ a ∈ A, rd_entry0_sat_l(i,a,f) ∧ rd_entry0_sat_l(v,a,F)⟫
private set_predicate Word / word_m (w A f) in M := ⟪∃ n ∈ w, Fn0_d(n,A,f)⟫

include Z in
theorem gh_norm_successor_finite_trace_stock {w V U A : M.Domain} (hw : M.IsOmega w)
    (tv : M.TransitiveSet V) (rud : Rd_closed_d V) (wv : M.MemberSubset w V) (wu : M.mem w U)
    (step : Jh_step_d V U) (au : M.mem A U) : ∃ Y, M.mem Y U ∧ Fseq_space_d J w A Y := by
  have ur := (jh_step_spec_l K₁ step).1
  have vu := (jh_step_spec_l K₁ step).2.2
  obtain ⟨F,fu,names⟩ := gh_norm_successor_predecessor_names Z hw tv rud wv wu step au
  obtain ⟨P,pu,pairs⟩ := gh_club_product Z ur wu au
  obtain ⟨B,bu,box⟩ := gh_club_product Z ur pu vu
  let φ : Delta0UnarySchema 5 := {
    code := closedₛ traceRow_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) .newest
    delta0 := deltaₛ row_delta .. }
  let ρ : Env M 5 := ⟨fun k=>[w,A,V,F,P].get k,fun _=>V⟩
  obtain ⟨T,tu,cuts⟩ := gh_norm_successor_separation Z tv step bu φ ρ
    (Fin.cases wu (Fin.cases au (Fin.cases vu (Fin.cases fu (Fin.cases pu (fun k=>k.elim0))))))
  have cut t : M.mem t T ↔ M.mem t B ∧ TraceRow (M:=M) w A V F P t := by
    rw [cuts];simp only [φ,schema_eval,traceRow_sat_l Z.1];rfl
  have read p s : Rd_entry_d p s T ↔ M.mem s V ∧ TraceOut (M:=M) w A V F p s := by
    constructor
    · rintro ⟨t,ps,tt⟩
      obtain ⟨_,p',_,s',sv,ps',out⟩ := (cut t).mp tt
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M ps ps'
      exact ⟨sv,out⟩
    · rintro ⟨sv,out⟩
      obtain ⟨t,ps⟩ := J.total p s
      have pp : M.mem p P := by
        obtain ⟨i,iw,a,aa,ia,_⟩ := out
        exact (pairs p).mpr ⟨i,iw,a,aa,ia⟩
      exact ⟨t,ps,(cut t).mpr ⟨(box t).mpr ⟨p,pp,s,sv,ps⟩,p,pp,s,sv,ps,out⟩⟩
  obtain ⟨D,du,fib⟩ := ur.exists_l K .fibers tu vu tu
  have represents {n f : M.Domain} (nw : M.mem n w) (fn : M.IsSetFunctionFromTo J f n A) : M.mem f D := by
    let ψ : BinarySchema 3 := ⟨closedₛ choose_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest⟩
    let ξ : Env M 3 := ⟨fun k=>[A,F,f].get k,fun _=>A⟩
    have show' i v : ψ.denote ξ i v ↔ Choose (M:=M) A F f i v := by
      simp only [ψ,schema_eval,choose_sat_l Z.1];rfl
    obtain ⟨s,sf,sel⟩ := ZF.finite_uniformize_l J Z hw nw ψ ξ (Y:=V) (by
      intro i inn
      obtain ⟨a,aa,ia⟩ := fn.2.2 i inn
      obtain ⟨v,vv,va⟩ := names.1 a aa
      exact ⟨v,vv,(show' i v).mpr ⟨a,aa,ia,va⟩⟩)
    obtain ⟨e,_,ew⟩ := hw.1.1
    have sv := rd_finite_seq_mem_l Z hw rud (wv e ew) nw sf
    refine (fib f).mpr ⟨s,sv,fun p=>?_,⟩
    constructor
    · intro pf
      obtain ⟨i,aa,pc⟩ := fn.1.1 p pf
      have ia : Rd_entry_d i aa f := ⟨p,pc,pf⟩
      have inn := fn.input_mem_of_pairMember ia
      obtain ⟨v,vv,iv⟩ := sf.2.2 i inn
      obtain ⟨a,ar,ia',va⟩ := (show' i v).mp (sel i v iv)
      obtain rfl := fn.1.2 i aa a ia ia'
      exact (read p s).mpr ⟨sv,i,hw.transitive K n nw i inn,aa,ar,pc,v,vv,iv,va⟩
    · intro entry
      obtain ⟨_,i,_,a,aa,pc,v,vv,iv,va⟩ := (read p s).mp entry
      obtain ⟨a',aa',ia',va'⟩ := (show' i v).mp (sel i v iv)
      obtain rfl := names.unique Z vv aa aa' va va'
      obtain ⟨q,qc,qf⟩ := ia'
      exact J.unique pc qc ▸ qf
  let χ : Delta0UnarySchema 2 := {
    code := closedₛ word_m (.bound 1) (.bound 2) .newest
    delta0 := deltaₛ .existsMem _ (fn0_delta_l ..) }
  let η : Env M 2 := ⟨Fin.cases w (fun _=>A),fun _=>V⟩
  obtain ⟨Y,yu,cutsY⟩ := gh_norm_successor_separation Z tv step du χ η (Fin.cases wu (fun _=>au))
  have row f : M.mem f Y ↔ M.mem f D ∧ Word (M:=M) w A f := by
    rw [cutsY];simp only [χ,schema_eval,word_sat_l Z.1];rfl
  refine ⟨Y,yu,fun f=>(row f).trans ⟨?_,?_⟩⟩
  · rintro ⟨_,n,nw,fn⟩
    exact ⟨n,nw,fn0_function_l K fn⟩
  · rintro ⟨n,nw,fn⟩
    exact ⟨represents nw fn,n,nw,fn0_of_function_l K fn⟩

#print axioms gh_norm_successor_finite_trace_stock
end UltimateL.Intro.RankMarker
