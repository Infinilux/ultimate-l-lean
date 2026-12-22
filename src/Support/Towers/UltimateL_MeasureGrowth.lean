import UltimateL_GroundDecode
import UltimateL_StationarySlices
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.MeasureHullChain

/-!
# The successor step of Subclaim 2.17.2.1 for the expanded ground algebra

Ordinary measurable-cardinal completeness suffices. Neither a fine
measure on the enlarged universe nor an ambient set of all external
functions is postulated. The old-model graph and its large value use
the two-relation language, with the well-order as predicate.
-/
namespace UltimateL.MeasureStep
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Prelim UltimateL.CoveringInternal UltimateL.CaptureModel
universe u
variable {M : Structure.{u}} {ω μ U X R A s i Y T H f V ρ Γ b t : M.Domain}
    {r : M.Domain → M.Domain → Prop} (C : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l C
local notation "K" => ZF.modelsKP (ZFC.models_zf_l C)
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))

structure Measure (M : Structure.{u}) (μ U : M.Domain) : Prop where
  ord : M.IsOrdinal μ
  ultra : FilterZF.Maximal_d (ℳ := M) μ U
  nonprincipal : Ed_nonprincipal_d (M := M) U
  complete : Ed_complete_d (M := M) μ μ U

variable (meas : Measure M μ U)

include meas

theorem Measure.measurable (hw : M.IsOmega ω) (wμ : M.mem ω μ) : Measurable_d I μ :=
  ⟨ed_cardinal_l I Z meas.ord meas.ultra meas.nonprincipal meas.complete,
    ω,U,hw,wμ,meas.ultra,meas.nonprincipal,meas.complete⟩

theorem Measure.old (tr : M.TransitiveSet A)
    (elem : Elem M r A X) (ux : M.mem U X) (fx : M.mem f X)
    (fn : M.IsSetFunction I f) (ia : M.mem i A)
    (large : LargeFiber I U f i) : M.mem i X := by
  have fa := elem.1 _ fx
  have ua := elem.1 _ ux
  refine mem_of_definable elem ⟨2,fiberFormula,fiberParams U f,push_mem ux (fun _ => fx),
    ia,(fiber_sat K tr ua fa ia).mpr large,?_⟩
  intro y ya hy
  obtain ⟨T,tu,ty⟩ := (fiber_sat K tr ua fa ya).mp hy
  obtain ⟨L,lu,li⟩ := large
  obtain ⟨R,ru,rt,rl⟩ := meas.ultra.1.2.2.2 T L tu lu
  obtain ⟨s,sr⟩ := meas.ultra.2.1 R ru
  exact fn.2 s y i (ty s (rt s sr)) (li s (rl s sr))

/-- Intersect the internally chosen requirements over one small index set. -/
theorem Measure.choose {m : Nat} (φ : BinarySchema m) (τ : Env M m)
    (small : M.CardinalLess I X μ) (each : ∀ x, M.mem x X → ∃ t, M.mem t U ∧ φ.denote τ x t) :
    ∃ Q, M.mem Q U ∧ ∀ s, M.mem s Q → ∀ x, M.mem x X →
      ∃ t, M.mem s t ∧ φ.denote τ x t := by
  obtain ⟨F,fn,sel⟩ := ZFC.uniformize_formula_l I C φ τ each
  obtain ⟨β,bμ,e,inj⟩ := ZF.ordinal_small_bound_l I Z meas.ord small
  obtain ⟨Q,qu,spec⟩ := nm_indexed_intersection_l Z meas.ultra.1.2.1 meas.complete bμ inj
    (fn0_of_function_l K fn)
  refine ⟨Q,qu,?_⟩
  intro s sq x xx
  obtain ⟨t,_,xt⟩ := fn.2.2 x xx
  exact ⟨t,((spec _).mp sq).2 _ _ xt,sel x t xt⟩

set_predicate Holds / holds_m (f X i T) in M :=
  ⟪∀ s ∈ T, rd_entry0_sat_l(s,i,f) → i ∈ X⟫

theorem Measure.avoid (small : M.CardinalLess I V μ)
    (keep : ∀ x, M.mem x V → LargeFiber I U f x → M.mem x X) :
    ∃ Q, M.mem Q U ∧ ∀ s, M.mem s Q → ∀ x, M.mem x V → M.PairMember I s x f → M.mem x X := by
  let φ : BinarySchema 2 := {code := closedₛ holds_m (.bound 2) (.bound 3) (.bound 1) .newest}
  let τ : Env M 2 := ⟨Fin.cases f (fun _ => X),fun _ => X⟩
  have read i t : φ.denote τ i t ↔ Holds (M := M) f X i t := readₛ holds_sat_l Z.1 ..
  obtain ⟨Q,qu,spec⟩ := meas.choose C φ τ small (by
    intro i iv
    obtain ⟨E,he⟩ := mf_fiber_exists_l Z μ f i
    obtain ⟨P,pow⟩ := ZF.exists_powerSet Z μ
    obtain ⟨T,ht⟩ := KP.difference_exists_d K E μ
    rcases FilterZF.maximal_decides_d K pow meas.ultra (fun x h => ((he x).mp h).1) ht with eu|tu
    · have ix := keep i iv ⟨E,eu,fun y ey => ((he y).mp ey).2⟩
      exact ⟨μ,meas.ultra.1.2.1,(read i μ).mpr (fun _ _ _ => ix)⟩
    refine ⟨T,tu,(read i T).mpr ?_⟩
    intro s st si
    obtain ⟨sm,no⟩ := (ht s).mp st
    exact (no ((he s).mpr ⟨sm,si⟩)).elim)
  refine ⟨Q,qu,?_⟩
  intro s sq x xv
  obtain ⟨t,st,ok⟩ := spec s sq x xv
  exact (read _ _).mp ok s st

set_predicate Safe / safe_m (X V f T) in M using I :=
  ⟪Formula.satisfies_isFunction_iff(f) → ∀ s ∈ T, ∀ i ∈ V, rd_entry0_sat_l(s,i,f) → i ∈ X⟫

theorem Measure.point (hw : M.IsOmega ω) (wμ : M.mem ω μ)
    (tr : M.TransitiveSet A) (elem : Elem M r A X) (ux : M.mem U X)
    (small : M.CardinalLess I X μ) (lt : M.mem ρ μ) (rank : V_d I ρ V)
    (va : M.MemberSubset V A) :
    ∃ s, M.mem s μ ∧ (∀ b, M.mem b X → M.mem b μ → M.mem b s) ∧
      ∀ f, M.mem f X → M.IsSetFunction I f →
      ∀ i, M.mem i V → M.PairMember I s i f → M.mem i X := by
  have m := meas.measurable C hw wμ
  have reg := m.regular_l I Z
  obtain ⟨η,ημ,inj⟩ := ZFC.inaccessible_level_small_l I C hw wμ reg
    (m.strong_limit_l I C) lt rank
  have vsmall := strict_of_bound Z m.1 ημ inj
  let φ : BinarySchema 2 :=
    {code := closedₛ safe_m (.bound 2) (.bound 3) (.bound 1) .newest}
  let τ : Env M 2 := ⟨Fin.cases X (fun _ => V),fun _ => X⟩
  have read f t : φ.denote τ f t ↔ Safe C X V f t := readₛ safe_sat_l C Z.1 ..
  obtain ⟨Q,qu,spec⟩ := meas.choose C φ τ small (by
    intro f fx
    by_cases fn : M.IsSetFunction I f
    · obtain ⟨T,tu,val⟩ := meas.avoid C vsmall (f := f) (X := X)
        (fun x xv => meas.old C tr elem ux fx fn (va x xv))
      exact ⟨T,tu,(read _ _).mpr (fun _ => val)⟩
    · exact ⟨μ,meas.ultra.1.2.1,(read _ _).mpr (fun h => (fn h).elim)⟩)
  obtain ⟨ν,nμ,e,sm⟩ := ZF.ordinal_small_bound_l I Z meas.ord small
  obtain ⟨b,bμ,bd⟩ := mh_trace_bound_l Z reg nμ sm
  obtain ⟨s,sq,bs⟩ := nm_large_unbounded_l Z meas.ord meas.ultra meas.nonprincipal
    meas.complete qu b bμ
  have sμ := meas.ultra.1.1 Q qu s sq
  refine ⟨s,sμ,?_,?_⟩
  · intro t tx tm
    rcases bd t tx tm with eq|tb
    · exact eq.symm ▸ bs
    · exact (meas.ord.mem sμ).transitive b bs t tb
  intro f fx fn
  obtain ⟨t,st,ok⟩ := spec s sq f fx
  exact (read _ _).mp ok fn s st

local notation "ord(" R ")" => (fun x y => Rd_entry_d (M := M) x y R)

/-- The rank `V` to be preserved need not be an element of `X`. It is
enough to know a named larger target `T`, here V_Θ. -/
theorem Measure.grow (hw : M.IsOmega ω) (std : Omega_std_d ω) (wμ : M.mem ω μ)
    (lt : M.mem ρ μ) (rank : V_d I ρ V)
    (high : V_d I Γ A) (lim : M.IsLimitOrdinal Γ)
    (rel : M.IsSetRelationOn I R A) (wo : M.IsSetCodedWellOrder I R A)
    (vt : M.MemberSubset V T)
    (hx : XCond I .full ω μ ord(R) A [μ,U,T] X) :
    ∃ H, XCond I .full ω μ ord(R) A [μ,U,T] H ∧ M.MemberSubset X H ∧
      (∀ x, M.mem x V → M.mem x H → M.mem x X) ∧
      ∃ s, M.mem s μ ∧ M.mem s H ∧ ∀ b, M.mem b X → M.mem b μ → M.mem b s := by
  have tr := v_transitive_l I high
  have tx := hx.2.1 T (by simp)
  have mx := hx.2.1 μ (by simp)
  have card := (meas.measurable C hw wμ).1
  obtain ⟨s,sm,bd,safe⟩ := meas.point C hw wμ tr hx.1 (hx.2.1 U (by simp))
    hx.2.2 lt rank (fun x xv => tr T (hx.1.1 _ tx) x (vt _ xv))
  obtain ⟨L,sg⟩ := KP.exists_singleton K s
  have sa := tr _ (hx.1.1 _ mx) _ sm
  obtain ⟨B,H,un,dcl,xh,lh,cond⟩ := dcl_hull C hw std wμ card high lim rel wo hx
    (singleton_small Z hw wμ card sg) (fun y hy => ((sg y).mp hy).symm ▸ sa)
  refine ⟨H,cond,xh,?_,s,sm,lh _ ((sg s).mpr rfl),bd⟩
  intro i iv ih
  obtain ⟨f,df,fn,si⟩ := singleton_graph Z high lim hx.1 mx tx sm (vt _ iv)
    un sg ((dcl i).mp ih)
  exact safe f (mem_of_definable hx.1 df) fn i iv si

end UltimateL.MeasureStep
