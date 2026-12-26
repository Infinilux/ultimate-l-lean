import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureProjectionTower

/-! Select ordinal-coded section generators while leaving the original,
possibly nonordinal weak measure pool on its native carriers. -/
namespace UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

set_predicate Clean / clean_m (w Ω Q T s H) in M :=
 ⟪∀ n ∈ w, Fn0_d(n,w,s) → ∀ q ∈ H, Fn0_d(n,Ω,q) → ∀ b, Fn0_d(n,Q,b) →
   Td_zip_d(s,q,b) → b ∈ T⟫

set_predicate LargeImage / largeImage_m (c ν H) in M using I satisfies largeImage_sat_l :=
 ⟪∃ B ∈ ν, ∀ p ∈ B, ∃ q ∈ H, Fseq_recode_d(c,p,q)⟫

set_predicate ChoiceRow / choiceRow_m (w Ω Q T c B B₀ d a) in M using C, I, Z.1 satisfies choiceRow_sat_l :=
 ⟪∃ s ν H, kpair0_sat_l(d,s,ν) ∧ kpair0_sat_l(a,s,H) ∧ a ∈ B₀ ∧ H ∈ B ∧
    Clean(w,Ω,Q,T,s,H) ∧ ((∃ H' ∈ B, Clean(w,Ω,Q,T,s,H') ∧ largeImage_sat_l(c,ν,H')) →
      largeImage_sat_l(c,ν,H))⟫

include C in
/-- A countable family of checked generators; only gates that can be met
need be positive. At every other gate we use the empty clean set. -/
theorem select_coded_gates {w Ω Q T c V W B B₀ D o : M.Domain}
    (empty : ∀ x, ¬ M.mem x o) (oB : M.mem o B) (domain : M.IsCartesianProduct I D W V)
    (bound : M.IsCartesianProduct I B₀ W B) (numbered : ∃ t, Fn0_d w D t ∧ M.IsRangeOf I D t)
    :
    ∃ L, M.MemberSubset L B₀ ∧ (∃ t, Fn0_d w L t ∧ M.IsRangeOf I L t) ∧
      (∀ s H, Rd_entry_d s H L → Clean (M := M) w Ω Q T s H) ∧
      ∀ s ν, M.mem s W → M.mem ν V →
        (∃ H, M.mem H B ∧ Clean (M := M) w Ω Q T s H ∧ LargeImage C c ν H) →
        ∃ H, M.mem H B ∧ Rd_entry_d s H L ∧ LargeImage C c ν H := by
  let θ : Env M 7 := ⟨fun i => [w,Ω,Q,T,c,B,B₀].get i,fun _ => w⟩
  let φ : BinarySchema 7 := {code := closedₛ (choiceRow_m (.bound 2) (.bound 3) (.bound 4)
    (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 1) .newest)}
  have sat d a : φ.denote θ d a ↔ ChoiceRow C w Ω Q T c B B₀ d a :=
    readₛ choiceRow_sat_l C ..
  obtain ⟨Y,R,ff,rows⟩ := ZFC.collect_choice_l I C φ θ D (fun d hd => by
    obtain ⟨s,sw,ν,_,tag⟩ := (domain d).mp hd
    by_cases yes : ∃ H, M.mem H B ∧ Clean (M := M) w Ω Q T s H ∧ LargeImage C c ν H
    · obtain ⟨H,hB,clean,hit⟩ := yes
      obtain ⟨a,aH⟩ := I.total s H
      exact ⟨a,(sat d a).mpr ⟨s,ν,H,tag,aH,(bound a).mpr ⟨s,sw,H,hB,aH⟩,hB,clean,fun _ => hit⟩⟩
    · obtain ⟨a,ao⟩ := I.total s o
      exact ⟨a,(sat d a).mpr ⟨s,ν,o,tag,ao,(bound a).mpr ⟨s,sw,o,oB,ao⟩,oB,
        fun _ _ _ q ho => (empty q ho).elim,fun h => (yes h).elim⟩⟩)
  obtain ⟨L,ran⟩ := ZF.exists_range_of_setFunction Z I ff.1 ff.2.1
  obtain ⟨t,tt,onto⟩ := numbered
  obtain ⟨f,fn,comp⟩ := ZF.exists_compositionFunction Z I (fn0_function_l (ZF.modelsKP Z) tt) ff
  have low : M.IsSetFunctionFromTo I f w L := ⟨fn.1,fn.2.1,fun n hn => by
    obtain ⟨a,_,na⟩ := fn.2.2 n hn
    obtain ⟨_,d,_,da⟩ := (comp n a).mp na
    exact ⟨a,(ran a).mpr ⟨d,da⟩,na⟩⟩
  have range : M.IsRangeOf I L f := fun a => ⟨fun ha => by
    obtain ⟨d,da⟩ := (ran a).mp ha
    obtain ⟨n,nd⟩ := (onto d).mp (ff.input_mem_of_pairMember da)
    exact ⟨n,(comp n a).mpr ⟨(tt.bound_l nd).1,d,nd,da⟩⟩,fun ⟨_,na⟩ => low.output_mem_of_pairMember na⟩
  refine ⟨L,fun a ha => ?_,⟨f,fn0_of_function_l (ZF.modelsKP Z) low,range⟩,?_,?_⟩
  · obtain ⟨d,da⟩ := (ran a).mp ha
    obtain ⟨_,_,_,_,_,aB,_⟩ := (sat d a).mp (rows d a da)
    exact aB
  · rintro s H ⟨a,aH,ha⟩
    obtain ⟨d,da⟩ := (ran a).mp ha
    obtain ⟨s',_,H',_,aH',_,_,clean,_⟩ := (sat d a).mp (rows d a da)
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M aH aH'
    exact clean
  · intro s ν sw νV hit
    obtain ⟨d,tag⟩ := I.total s ν
    obtain ⟨a,_,da⟩ := ff.2.2 d ((domain d).mpr ⟨s,sw,ν,νV,tag⟩)
    obtain ⟨s',ν',H,tag',aH,_,hB,_,large⟩ := (sat d a).mp (rows d a da)
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag tag'
    exact ⟨H,hB,⟨a,aH,(ran a).mpr ⟨d,da⟩⟩,large hit⟩

end UltimateL.Intro.WeakCollapse.OrdinaryMeasures
