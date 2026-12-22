import UltimateL_WoodinSteelMixedTreeSound
import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureForcingCandidate

/-! A raw row and the filter it generates do not have the same members.
The tower test nevertheless has exactly the same complete threads in
the sense of existence against every internal test sequence. -/
namespace UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
universe u v
variable {N : Structure.{v}} (W : N.Models ZF)
local_alias "K" => kp_pair_l (ZF.modelsKP W)

private set_predicate FineTest / fineTest_m (D T n B) in N :=
  ⟪(∃ U, rd_entry0_sat_l(n,U,T) ∧ B ∈ U) ∧ ∃ A, rd_entry0_sat_l(n,A,D) ∧ B ⊆ A⟫

include W in
/-- Rowwise downward cofinality transports actual countable-thread tests.
The simultaneous refinement is a set inside the model, even if the
input test sequence was added by forcing. -/
theorem steel_refine_thread (CN : N.Models ZFC) {w P T T' : N.Domain}
    (refines : ∀ n, N.mem n w → ∀ A U', Rd_entry_d n U' T' → N.mem A U' →
      ∃ U B, Rd_entry_d n U T ∧ N.mem B U ∧ N.MemberSubset B A) :
    Rq_thread_complete_d w P T → Rq_thread_complete_d w P T' := by
  intro complete C D df tests
  let ρ : Env N 2 := ⟨fun i => [T,D].get i, fun _ => w⟩
  let φ : BinarySchema 2 := {code := closedₛ (fineTest_m (.bound 3) (.bound 2) (.bound 1) .newest)}
  have sat n B : φ.denote ρ n B ↔ FineTest (N:=N) D T n B := readₛ fineTest_sat_l W.1 ..
  obtain ⟨C₀,D₀,df₀,graph⟩ := ZFC.collect_choice_l K CN φ ρ w (fun n nw => by
    obtain ⟨A,_,na⟩ := df.2.1 n nw
    obtain ⟨V,nv,av⟩ := tests n A na
    obtain ⟨U,B,nu,bu,ba⟩ := refines n nw A V nv av
    exact ⟨B,(sat n B).mpr ⟨⟨U,nu,bu⟩,A,na,ba⟩⟩)
  have row {n B} (nb : Rd_entry_d n B D₀) := (sat n B).mp (graph n B nb)
  obtain ⟨h,fh,pass⟩ := complete C₀ D₀ (fn0_of_function_l (ZF.modelsKP W) df₀)
    (fun _ _ nb => (row nb).1)
  refine ⟨h,fh,?_⟩
  intro n A na
  obtain ⟨B,_,nb⟩ := df₀.2.2 n (df.bound_l na).1
  obtain ⟨A',na',ba⟩ := (row nb).2
  obtain rfl := (fn0_function_l (ZF.modelsKP W) df).1.2 n A' A na' na
  obtain ⟨p,pb,rest⟩ := pass n B nb
  exact ⟨p,ba p pb,rest⟩

variable {M : Structure.{u}} (Z : M.Models ZF) (e : FullMap M N)
include Z W in
/-- The recoding can use a new omega sequence of raw rows from a new
ambient subpool. No global equality between the raw and generated
measures is assumed, nor is the tower required to be native. -/
theorem steel_aligned_threads_iff (CN : N.Models ZFC)
    {w P κ θ U₀ C J : M.Domain} {V U' J' π T T' : N.Domain}
    (old : Rq_pool_quotients_d Z w P θ U₀ C J)
    (lifted : Rq_pool_alignment_d W e.map κ θ U₀ J U' J' π)
    (sub : N.MemberSubset V (e.map U₀)) (ft : Fn0_d (e.map w) V T)
    (rec : Fseq_recode_d K π T T') :
    Rq_thread_complete_d (e.map w) (e.map P) T ↔
      Rq_thread_complete_d (e.map w) (e.map P) T' := by
  have row {u v} (uv : Rd_entry_d u v π) (hu : N.mem u (e.map U₀)) :
      (∀ A, N.mem A v → ∃ B, N.mem B u ∧ N.MemberSubset B A) ∧ N.MemberSubset u v := by
    obtain ⟨U,uU,rfl⟩ := (e.full U₀ u).mp hu
    obtain ⟨c,_,uc⟩ := old.function.2.1 U uU
    obtain ⟨_,X,A,δ,q,_,code,_,ult,_⟩ := old.row U c uc
    obtain ⟨_,_,_,_,_,_,_,basis,_,_⟩ := lifted.read U c X A δ q v uc code uv
    refine ⟨fun A av => ?_,fun A au => ?_⟩
    · obtain ⟨_,B,bu,ba⟩ := (basis A).mp av
      exact ⟨e.map B,e.mem.mpr bu,ba⟩
    · obtain ⟨B,bu,rfl⟩ := (e.full U A).mp au
      exact (basis (e.map B)).mpr ⟨(image_subset_iff_l e.map e.inj e.full).mpr (ult.1.1 B bu),
        B,bu,fun _ h => h⟩
  constructor
  · apply steel_refine_thread W CN
    intro n _ A v nv av
    obtain ⟨u,nu,uv⟩ := (rec.2 n v).mp nv
    obtain ⟨B,bu,ba⟩ := (row uv (sub _ (ft.bound_l nu).2)).1 A av
    exact ⟨u,B,nu,bu,ba⟩
  · apply steel_refine_thread W CN
    intro n _ A u nu au
    have hu := sub _ (ft.bound_l nu).2
    obtain ⟨v,_,uv⟩ := lifted.map.1.1.2.2 u hu
    exact ⟨v,A,(rec.2 n v).mpr ⟨u,nu,uv⟩,(row uv hu).2 A au,fun _ h => h⟩

#print axioms steel_refine_thread
#print axioms steel_aligned_threads_iff
end UltimateL.Intro.WeakCollapse.OrdinaryMeasures
