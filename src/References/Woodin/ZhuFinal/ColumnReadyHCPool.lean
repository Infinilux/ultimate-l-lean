import ColumnReadyRelativeObChoice
import LowHCBijection
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.RouteUniform
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 1200000

set_predicate VpHCBounded / vp_hc_bounded_m (V w a) in M satisfies vp_hc_bounded_read :=
  ⟪∃T∈V,∃h∈V,Formula.satisfies_isTransitive_iff(T)∧a∈T∧Fn0_d(T,w,h)∧
    ∀x∈T,∀y∈T,∀i∈w,rd_entry0_sat_l(x,i,h)→rd_entry0_sat_l(y,i,h)→GhEqual(x,y)⟫
theorem vp_hc_bounded_delta {n} (V w a : Term n) : (vp_hc_bounded_m V w a).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (.forallMem _ (.forallMem _ (.mem ..)))
    (.conj (.mem ..) (.conj (fn0_delta_l ..)
      (.forallMem _ (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..)
        (.imp (rd_entry0_delta_l ..) (.atom ..))))))))))

theorem vp_hc_bounded_iff {w V a : M.Domain}
    (hw : M.IsOmega w) (vt : M.TransitiveSet V)
    (all : ∀B,M.TransitiveSet B→M.CardinalLessOrEqual I B w→M.mem B V) :
    VpHCBounded V w a ↔ Kh_counted_d w a := by
  constructor
  · rintro ⟨T,_,h,_,tt,at',hf,hi⟩
    exact ⟨T,h,tt,at',hf,hi⟩
  · rintro ⟨T,h,tt,at',hf,hi⟩
    have size : M.CardinalLessOrEqual I T w :=
      ⟨h,fn0_function_l K hf,fun x y i xi yi=>hi x (hf.bound_l xi).1 y (hf.bound_l yi).1 i (hf.bound_l xi).2 xi yi⟩
    have tv := all T tt size
    obtain ⟨T',ins⟩ := KP.exists_insert K T T
    have tt' : M.TransitiveSet T' := fun x xt y yx=>(ins y).mpr (.inl (((ins x).mp xt).elim
      (fun xt=>tt x xt y yx) (fun eq=>eq ▸ yx)))
    have ts := ZF.countable_insert_l I Z hw size ins
    obtain ⟨g,gf⟩ := ts
    have thc : Kh_counted_d w T := ⟨T',g,tt',(ins T).mpr (.inr rfl),fn0_of_function_l K gf.1,
      fun x _ y _ i _ xi yi=>gf.2 x y i xi yi⟩
    obtain ⟨W,wi⟩ := KP.exists_insert K w w
    have wt : M.TransitiveSet W := fun x xw y yx=>(wi y).mpr (.inl (((wi x).mp xw).elim
      (fun xw=>(hw.isOrdinal K).transitive x xw y yx) (fun eq=>eq ▸ yx)))
    have ws := ZF.countable_insert_l I Z hw (ZF.exists_inclusionInjection Z I (fun _ h=>h)) wi
    obtain ⟨k,kf⟩ := ws
    have whc : Kh_counted_d w w := ⟨W,k,wt,(wi w).mpr (.inr rfl),fn0_of_function_l K kf.1,
      fun x _ y _ i _ xi yi=>kf.2 x y i xi yi⟩
    obtain ⟨B,j,bt,hb,jf,ji⟩ := hc_function_of_hc Z hw thc whc (fn0_function_l K hf)
    have bsize : M.CardinalLessOrEqual I B w :=
      ⟨j,fn0_function_l K jf,fun x y i xi yi=>ji x (jf.bound_l xi).1 y (jf.bound_l yi).1 i (jf.bound_l xi).2 xi yi⟩
    exact ⟨T,tv,h,vt B (all B bt bsize) h hb,tt,at',hf,hi⟩

theorem vp_ready_hc_pool {S U β w V : M.Domain}
    (st : M.TransitiveSet S) (lim : M.IsLimitOrdinal β) (lev : Ja_d S β U)
    (hw : M.IsOmega w) (wu : M.mem w U) (vt : M.TransitiveSet V) (vu : M.mem V U)
    (all : ∀B,M.TransitiveSet B→M.CardinalLessOrEqual I B w→M.mem B V) :
    ∃H,M.mem H U∧∀a,M.mem a H↔Kh_counted_d w a := by
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ vp_hc_bounded_m (.bound 1) (.bound 2) .newest
    delta0 := deltaₛ vp_hc_bounded_delta .. }
  let ρ : Env M 2 := ⟨fun i=>[V,w].get i,fun _=>V⟩
  obtain ⟨H,hu,read⟩ := plain_jensen_limit_separation Z lim st lev vu φ ρ
    (Fin.cases vu (Fin.cases wu (fun i=>i.elim0)))
  have row a : M.mem a H↔M.mem a V∧VpHCBounded V w a := by
    rw [read];simp only [schema_read,φ]
    rw [vp_hc_bounded_read Z.1];rfl
  refine ⟨H,hu,fun a=>?_⟩
  constructor
  · intro ha
    exact (vp_hc_bounded_iff Z hw vt all).mp ((row a).mp ha).2
  · intro hc
    have b := (vp_hc_bounded_iff Z hw vt all).mpr hc
    have av : M.mem a V := by
      obtain ⟨T,tv,_,_,_,at',_,_⟩ := b
      exact vt T tv a at'
    exact (row a).mpr ⟨av,b⟩

#print axioms vp_hc_bounded_iff
#print axioms vp_ready_hc_pool
end UltimateL.RouteCol

