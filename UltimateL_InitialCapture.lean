import UltimateL_NativeProjection
import UltimateL_CaptureReflection
import YesMetaZFC.Model.Forcing.Extension.Generic

/-!
# Footnote 8: choose the high generic capturing the prescribed condition

A stationary support trace is taken through a model containing all ten
parameters and arbitrarily many additional finite parameters. The empty support case is separate, because the stationary
lifting lemma uses a point of the support to code constants. For an
externally countable presentation we also construct the generic itself.
-/
namespace UltimateL.CoveringInternal
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Stationary
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Prelim UltimateL.CaptureModel
universe u
variable {D : Structure.{u}} {a : Parameters D} (C : D.Models ZFC)
    {P R : D.Domain}
local notation "Z" => ZFC.models_zf_l C
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))

theorem capture_with_parameter (A : a.Data I) (strong : D.IsStrongLimitCardinal I a.delta)
    {n : Nat} (v : Fin n → D.Domain) (ht : ∀ i, D.mem (v i) a.high) :
    ∃ X, a.HighCond I X ∧ Captures D X a.p ∧ ∀ i, D.mem (v i) X := by
  obtain ⟨W,_,_,upper⟩ := (Parameters.Data.posets C A).2
  have tr := v_transitive_l I A.highRank
  have pa := A.highInside a.p (by simp [Parameters.highNames])
  obtain ⟨d,t,g,s,sk',tuples,prod,_⟩ := skolem_exists I C A.towerData.omega tr
    ⟨a.p,pa⟩ (relation_subset Z upper.limit A.highRank upper.coded)
  have sk : SkolemGraph I a.omega a.high d t g a.relation :=
    sk'.agree I (fun x hx y hy => (upper.agrees x hx y hy).symm)
  let ps := (List.ofFn v ++ a.highNames).get
  have high (i) : D.mem (ps i) a.high := by
    have hm : ps i ∈ List.ofFn v ++ a.highNames := List.get_mem _ i
    rcases List.mem_append.mp hm with h|h
    · obtain ⟨j,eq⟩ := List.mem_ofFn.mp h
      exact eq ▸ ht j
    · exact A.highInside _ h
  have params (X) (h : ∀ i, D.mem (ps i) X) : ∀ x, x ∈ a.highNames → D.mem x X := by
    intro x hx
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp (List.mem_append_right (List.ofFn v) hx)
    exact h i
  have extra (X) (h : ∀ i, D.mem (ps i) X) : ∀ i, D.mem (v i) X := by
    intro i
    have him : v i ∈ List.ofFn v := List.mem_ofFn.mpr ⟨i,rfl⟩
    obtain ⟨j,eq⟩ := List.mem_iff_get.mp (List.mem_append_left a.highNames him)
    exact eq ▸ h j
  obtain ⟨_,U,_,un,stat⟩ := A.towerData.carrier.refines.valid a.p A.condition
  have inside : Sub D U a.high := by
    intro x xu
    obtain ⟨y,yp,xy⟩ := (un x).mp xu
    exact tr y (tr _ pa y yp) x xy
  by_cases nonempty : ∃ x, D.mem x U
  · obtain ⟨X,Y,el,small,h,yp,hit⟩ := stationary_model C A.towerData.omega A.above
      A.regular.isCardinal sk tuples prod stat inside nonempty
      (condition_small C A.towerData.omega A.above A.regular strong A.towerData.rank
        A.towerData.carrier A.condition) ps high
    exact ⟨X,⟨el,params X h,small⟩,⟨U,Y,un,hit,yp⟩,extra X h⟩
  obtain ⟨B,finite,read⟩ := ZF.finite_params_l I Z A.towerData.omega ps
  have ba : D.MemberSubset B a.high := by
    intro y yb
    obtain ⟨i,rfl⟩ := (read y).mp yb
    exact high i
  have small : Small I a.kind a.omega a.delta B := by
    have count := ZF.finite_countable_l I Z A.towerData.omega finite
    cases a.kind with
    | full => exact strict_of_bound Z A.regular.isCardinal A.above count
    | countable => exact count
  obtain ⟨_,_,X,_,_,_,_,_,hu⟩ := ZF.fc_hull_chain_l I Z A.towerData.omega (T := t) sk.fn ba
  obtain ⟨Y,yp⟩ := stat.2.2.1
  refine ⟨X,⟨sk.elementary hu.2.1 hu.2.2.1,params X
    (fun i => hu.1 _ ((read _).mpr ⟨i,rfl⟩)),
    sk.small_hull C A.towerData.omega A.above A.regular.isCardinal small hu⟩,⟨U,Y,un,?_,yp⟩,
    extra X (fun i => hu.1 _ ((read _).mpr ⟨i,rfl⟩))⟩
  intro y
  exact ⟨fun yy => (nonempty ⟨y,stat.2.1 Y yp _ yy⟩).elim,
    fun h => (nonempty ⟨y,h.2⟩).elim⟩

theorem initial_capture (A : a.Data I) (strong : D.IsStrongLimitCardinal I a.delta) :
    ∃ X, a.HighCond I X ∧ Captures D X a.p := by
  obtain ⟨X,hx,cap,_⟩ := capture_with_parameter C A strong
    (fun _ : Fin 0 => a.p) (fun i => i.elim0)
  exact ⟨X,hx,cap⟩

theorem initial_generic (enum : Nat → D.Domain) (onto : Function.Surjective enum)
    (A : a.Data I) (strong : D.IsStrongLimitCardinal I a.delta)
    (side : Side a I P R) :
    ∃ K, Generic_d D P R P K ∧ ∃ X, K X ∧ Captures D X a.p := by
  obtain ⟨X,hx,cap⟩ := initial_capture C A strong
  have xp := (side.carrier X).mpr hx
  obtain ⟨K,gen,kx⟩ := internal_generic_l (side.cond_order C) enum onto xp
    (fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) P (eq ▸ xp))
  exact ⟨K,gen,X,kx,cap⟩

end UltimateL.CoveringInternal
