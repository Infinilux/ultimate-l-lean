import UBStrongCodeCountableMeet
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

/-- Simultaneous exact truth on every row of an internally countable
test table. A truth value false is treated by maximality. This is the
countable, not externally finite, fragment required by partial
isomorphisms of the ordinal quotient. -/
theorem vp_countable_truth_chart {w D U I H V E : M.Domain}
    (hw : M.IsOmega w) (ultra : Maximal_d (ℳ:=M) D U) (cc : FilterZF.Cc_d w D U)
    (enum : M.IsSetFunctionFromTo J E w I) (onto : M.IsSetSurjectiveOnto J E w I)
    (truth : ∀ i,M.mem i I →
      (M.mem i V ↔ ∃ A,M.mem A U ∧ ∀ d,M.mem d A → Rd_entry_d d i H)) :
    ∃ A,M.mem A U ∧ ∀ d,M.mem d A → ∀ i,M.mem i I →
      (Rd_entry_d d i H ↔ M.mem i V) := by
  obtainₛ (point) F,fn,read := ⟪n ∈ w ↦ A ∈ U |
    ∃ i,rd_entry0_sat_l(n,i,E) ∧
      ∀ d,d ∈ A ↔ d ∈ D ∧ (rd_entry0_sat_l(d,i,H) ↔ i ∈ V)⟫ using J
  case value =>
    intro n nw
    obtain ⟨i,iI,ni⟩ := enum.2.2 n nw
    obtainₛ A,a := ⟪d ∈ D | rd_entry0_sat_l(d,i,H) ↔ i ∈ V⟫
    have au : M.mem A U := by
      by_cases pos : M.mem i V
      · obtain ⟨B,bu,bh⟩ := (truth i iI).mp pos
        exact ultra.1.2.2.1 B A bu
          (fun d db=>(a d).mpr ⟨ultra.1.1 B bu d db,⟨fun _=>pos,fun _=>bh d db⟩⟩)
          (fun d da=>((a d).mp da).1)
      · obtainₛ C,c := ⟪d ∈ D | rd_entry0_sat_l(d,i,H)⟫
        obtainₛ P,pow := ⟪𝒫(D)⟫
        have neg : ∀ d,M.mem d A ↔ M.mem d D ∧ ¬ M.mem d C := fun d =>
          (a d).trans (and_congr_right fun dd=>⟨fun h hc=>pos (h.mp ((c d).mp hc).2),
            fun h=>⟨fun di=>(h ((c d).mpr ⟨dd,di⟩)).elim,fun pv=>(pos pv).elim⟩⟩)
        rcases maximal_decides_d K pow ultra (fun d dc=>((c d).mp dc).1) neg with cu|au
        · exact (pos ((truth i iI).mpr ⟨C,cu,fun d dc=>((c d).mp dc).2⟩)).elim
        · exact au
    refine ⟨A,au,⟨i,ni,a⟩,?_⟩
    rintro B ⟨j,nj,b⟩
    have eq := enum.1.2 n j i nj ni
    subst j
    exact Z.1.eq_of_same_members A B fun d=>(a d).trans (b d).symm
  obtain ⟨A,au,all⟩ := vp_cc_large_intersection Z hw ultra cc (fn0_of_function_l K fn)
  refine ⟨A,au,fun d da i iI=>?_⟩
  obtain ⟨n,nw,ni⟩ := onto i iI
  obtain ⟨B,_,nb⟩ := fn.2.2 n nw
  obtain ⟨_,j,nj,b⟩ := (read n B).mp nb
  have eq := enum.1.2 n j i nj ni
  subst j
  exact ((b d).mp (((all d).mp da).2 n B nw nb)).2

#print axioms vp_countable_truth_chart
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
