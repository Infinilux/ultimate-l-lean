import UltimateL_WoodinGHCodedMeasureMatrix
import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureRankRepresentatives

/-! A genuinely jointly complete tower in a GH coded model remains
jointly complete in the ambient model once its actual test matrices
are covered. Unlike completing each row separately, the proof
recovers the whole varying sequence and one common branch. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal LargeCardinal
open UltimateL.Sealing
universe u v
variable {K : Structure.{u}} {M : Structure.{v}}
variable (k : K.Models KP) (Z : M.Models ZF) (e : FullMap K M)
local_alias "I" => kp_pair_l k
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

include k Z in
/-- The coded tower's true branch property transfers to the ambient
model, using only the single incidence carrier for all levels. In
particular each ambient countable sequence of measure-one tests is
handled as one sequence, not by unrelated per-level choices. -/
theorem gh_ambient_joint_completeness_of_coded_incidence {w p N L P B : K.Domain}
    (power : K.IsPowerSetOf P L)
    (prod : K.IsCartesianProduct I B w L)
    (bounds : ∀ n U A, Rd_entry_d n U N → K.mem A U → K.MemberSubset A L)
    (covered : ∀ T, M.MemberSubset T (e.map B) → ∃ t : K.Domain, e.map t = T)
    (complete : Rq_thread_complete_d w p N) :
    Rq_thread_complete_d (e.map w) (e.map p) (e.map N) := by
  let k' := ZF.modelsKP Z
  have read := image_entry_iff_l e.map e.inj e.full (KP.exists_pair k) Z.1
  have pull {F : K.Domain} {n U : M.Domain} (hit : Rd_entry_d n U (e.map F)) :=
    image_entry_pull_l k Z.1 e.map e.inj e.full hit
  have sub {a b : K.Domain} :=
    image_subset_iff_l e.map e.inj e.full (a := a) (b := b)
  have fnUp {a b f : K.Domain} (ff : Fn0_d a b f) : Fn0_d (e.map a) (e.map b) (e.map f) :=
    fn0_of_function_l k' (KP.kp_function_from_to_image_l k k' e.map e.inj e.full
      (fn0_function_l k ff))
  intro C A tests large
  have testBound {n Q : M.Domain} (hit : Rd_entry_d n Q A) : M.mem Q (e.map P) := by
    obtain ⟨U,nu,qu⟩ := large n Q hit
    obtain ⟨i,u,iu,rfl,rfl⟩ := pull nu
    obtain ⟨q,qu,rfl⟩ := (e.full u Q).mp qu
    exact e.mem.mpr ((power q).mpr (bounds i u q iu (e.mem.mp qu)))
  have tests' : Fn0_d (e.map w) (e.map P) A := by
    refine ⟨?_,?_,?_⟩
    · intro t ht
      obtain ⟨n,nw,Q,_,pair⟩ := tests.1 t ht
      exact ⟨n,nw,Q,testBound ⟨t,pair,ht⟩,pair⟩
    · intro n nw
      obtain ⟨Q,_,nQ⟩ := tests.2.1 n nw
      exact ⟨Q,testBound nQ,nQ⟩
    · intro n nw Q _ R _ nq nr
      exact tests.2.2 n nw Q (tests.bound_l nq).2 R (tests.bound_l nr).2 nq nr
  obtain ⟨a,fa,rfl⟩ := gh_coded_measure_sequence_of_incidence_cover k Z e prod
    (fun q qP => (power q).mp qP) covered tests'
  have oldLarge : Rq_thread_large_d N a := by
    intro n Q nQ
    obtain ⟨U,nU,qu⟩ := large (e.map n) (e.map Q) ((read n Q a).mp nQ)
    obtain ⟨i,u,iu,ei,rfl⟩ := pull nU
    have eq := e.inj ei
    subst i
    exact ⟨u,iu,e.mem.mp qu⟩
  obtain ⟨b,fb,branch⟩ := complete P a fa oldLarge
  refine ⟨e.map b,fnUp fb,fun n Q nQ => ?_⟩
  obtain ⟨i,q,iq,rfl,rfl⟩ := pull nQ
  obtain ⟨r,rq,fr,rb⟩ := branch i q iq
  exact ⟨e.map r,e.mem.mpr rq,fnUp fr,sub.mpr rb⟩

include k Z in
/-- The incidence-carrier coverage is itself implied by the exact
subset coding of a single ordinal bound for the product. The ordinal
injection is an actual graph in the coded model. -/
theorem gh_ambient_joint_completeness_of_coded_ordinal_power {w p N L P B η f : K.Domain}
    (power : K.IsPowerSetOf P L)
    (prod : K.IsCartesianProduct I B w L)
    (bounds : ∀ n U A, Rd_entry_d n U N → K.mem A U → K.MemberSubset A L)
    (fF : K.IsSetInjectionFromTo I f B η)
    (covered : ∀ T, M.MemberSubset T (e.map η) → ∃ t : K.Domain, e.map t = T)
    (complete : Rq_thread_complete_d w p N) :
    Rq_thread_complete_d (e.map w) (e.map p) (e.map N) :=
  gh_ambient_joint_completeness_of_coded_incidence k Z e power prod bounds
    (gh_coded_subsets_of_injection k Z e fF covered) complete

#print axioms gh_ambient_joint_completeness_of_coded_incidence
#print axioms gh_ambient_joint_completeness_of_coded_ordinal_power
end UltimateL.Intro.RankMarker
