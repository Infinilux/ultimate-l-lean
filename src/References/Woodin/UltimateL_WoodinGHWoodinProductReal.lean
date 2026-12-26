import UltimateL_WoodinGHWoodinProductDelta
import UltimateL_WoodinGHWoodinProductFixed

/-! # Diagonal reals and finite words survive the native collapse literally

Only a real actually present in each row has a diagonal section. Whenever
one does exist, the native value is the same ambient real, even in
nonstandard object models. This applies equally to finite words. -/
namespace UltimateL.Intro.RankMarker.WoodinProduct.Hod
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal FilterZF
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {I U F P w : M.Domain}
variable (hw : M.IsOmega w) (dc : Dc_d J w) (params : Fn0_d I P F) (u : Maximal_d (ℳ:=M) I U) (cc : Cc_d w I U)
local_alias "e" => fullMap Z hw dc params u cc

theorem rigid_natural {n : M.Domain} (nw : M.mem n w) :
    ∃ s : Section I F, (∀ i : Index I, val s i=n) ∧ e.map (germ u.1 s)=n := by
  obtain ⟨y,cv⟩ := constant_value_exists (F:=F) Z hw dc params u cc ((hw.isOrdinal K).mem nw)
  obtain ⟨s,sr,sy⟩ := (constant_value_iff Z hw dc params u cc).mp cv
  exact ⟨s,sr,sy.trans (constant_value_nat Z hw dc params u cc nw cv).symm⟩

theorem rigid_omega : ∃ s : Section I F, (∀ i : Index I, val s i=w) ∧ e.map (germ u.1 s)=w := by
  obtain ⟨y,cv⟩ := constant_value_exists (F:=F) Z hw dc params u cc (hw.isOrdinal K)
  obtain ⟨s,sr,sy⟩ := (constant_value_iff Z hw dc params u cc).mp cv
  exact ⟨s,sr,sy.trans (constant_value_omega Z hw dc params u cc cv).symm⟩

include Z hw dc params u cc in
theorem constant_nat_graph {a x y : M.Domain} (bound : M.MemberSubset a w) (ad : ConstantValue I U F a a)
    (fx : Fn0_d a w x) (cv : ConstantValue I U F x y) : x=y := by
  obtain ⟨s,sr,se⟩ := (constant_value_iff Z hw dc params u cc).mp cv
  obtain ⟨l,lr,le⟩ := (constant_value_iff Z hw dc params u cc).mp ad
  obtain ⟨b,br,be⟩ := rigid_omega Z hw dc params u cc
  have fy' := (native_functions Z hw dc params u cc l b s).mpr ⟨I,u.1.2.1,fun i _ => by
    change Fn0_d (val l i) (val b i) (val s i)
    rw [lr i,br i,sr i]; exact fx⟩
  rw [le,be,se] at fy'
  have equivalence {n m : M.Domain} (nw : M.mem n w) (mw : M.mem m w) :
      Rd_entry_d n m y ↔ Rd_entry_d n m x := by
    obtain ⟨c,cr,ce⟩ := rigid_natural Z hw dc params u cc nw
    obtain ⟨d,dr,de⟩ := rigid_natural Z hw dc params u cc mw
    have rr := native_entry Z hw dc params u cc c d s
    rw [ce,de,se] at rr
    exact rr.trans ⟨fun h => (large_constant u _).mp (large_mono h (fun i h => by simpa only [cr i,dr i,sr i] using h)),
      fun h => ⟨I,u.1.2.1,fun i _ => by
        change Rd_entry_d (val c i) (val d i) (val s i)
        rw [cr i,dr i,sr i]; exact h⟩⟩
  apply (fn0_function_l K fx).1.1.eq_of_pairMember_iff Z.1 (fn0_function_l K fy').1.1
  intro n m
  exact ⟨fun h => (equivalence (bound n (fx.bound_l h).1) (fx.bound_l h).2).mpr h,
    fun h => (equivalence (bound n (fy'.bound_l h).1) (fy'.bound_l h).2).mp h⟩

include Z hw dc params u cc in
theorem constant_real {x y : M.Domain} (fx : Fn0_d w w x) (cv : ConstantValue I U F x y) : x=y := by
  obtain ⟨b,br,be⟩ := rigid_omega Z hw dc params u cc
  exact constant_nat_graph Z hw dc params u cc (fun _ h => h)
    ((constant_value_iff Z hw dc params u cc).mpr ⟨b,br,be⟩) fx cv

include Z hw dc params u cc in
theorem constant_word {n x y : M.Domain} (nw : M.mem n w) (fx : Fn0_d n w x)
    (cv : ConstantValue I U F x y) : x=y := by
  obtain ⟨l,lr,le⟩ := rigid_natural Z hw dc params u cc nw
  exact constant_nat_graph Z hw dc params u cc ((hw.isOrdinal K).transitive n nw)
    ((constant_value_iff Z hw dc params u cc).mpr ⟨l,lr,le⟩) fx cv

#print axioms constant_real
#print axioms constant_word
end UltimateL.Intro.RankMarker.WoodinProduct.Hod
