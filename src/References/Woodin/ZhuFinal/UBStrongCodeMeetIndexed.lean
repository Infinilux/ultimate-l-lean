import UBStrongCodeClassGraph
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 1000000

/-- Countable intersections indexed by any actual set injecting into
the internal omega. Empty index sets are allowed. -/
theorem vp_countable_index_meet {w D U I W e : M.Domain}
    (hw : M.IsOmega w) (ultra : Maximal_d (ℳ:=M) D U) (cc : FilterZF.Cc_d w D U)
    (ef : M.IsSetInjectionFromTo J e I w)
    (large : ∀ i,M.mem i I → ∃ A,M.mem A U ∧
      ∀ d,M.mem d A ↔ M.mem d D ∧ Rd_entry_d d i W) :
    ∃ A,M.mem A U ∧ ∀ d,M.mem d A → ∀ i,M.mem i I → Rd_entry_d d i W := by
  obtainₛ (point) F,fn,read := ⟪n ∈ w ↦ B ∈ U |
    ((∃ i ∈ I,rd_entry0_sat_l(i,n,e) ∧ ∀ d,d ∈ B ↔ d ∈ D ∧ rd_entry0_sat_l(d,i,W)) ∨
      ((∀ i ∈ I,¬ rd_entry0_sat_l(i,n,e)) ∧ B=D))⟫ using J
  case value =>
    intro n nw
    by_cases yes : ∃ i,M.mem i I ∧ Rd_entry_d i n e
    · obtain ⟨i,ii,in'⟩ := yes
      obtain ⟨B,bu,law⟩ := large i ii
      refine ⟨B,bu,.inl ⟨i,ii,in',law⟩,?_⟩
      rintro C (⟨j,jj,jn,cl⟩|⟨no,_⟩)
      · have eq := ef.2 j i n jn in'
        subst j
        exact Z.1.eq_of_same_members B C fun d=>(law d).trans (cl d).symm
      · exact (no i ii in').elim
    · exact ⟨D,ultra.1.2.1,.inr ⟨fun i ii ie=>yes ⟨i,ii,ie⟩,rfl⟩,
        fun C h=>h.elim (fun ⟨i,ii,in',_⟩=>(yes ⟨i,ii,in'⟩).elim)
          (fun h=>h.2.symm)⟩
  obtain ⟨A,au,all⟩ := vp_cc_large_intersection Z hw ultra cc (fn0_of_function_l K fn)
  refine ⟨A,au,fun d da i ii=>?_⟩
  obtain ⟨n,nw,in'⟩ := ef.1.2.2 i ii
  obtain ⟨B,_,nb⟩ := fn.2.2 n nw
  have hit := ((all d).mp da).2 n B nw nb
  rcases ((read n B).mp nb).2 with ⟨j,jj,jn,law⟩|⟨no,_⟩
  · have eq := ef.2 j i n jn in'
    subst j
    exact ((law d).mp hit).2
  · exact (no i ii in').elim

#print axioms vp_countable_index_meet
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
