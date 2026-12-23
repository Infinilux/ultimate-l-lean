import UltimateL_WoodinGHHoldPriorWrite
import UltimateL_WoodinGHHoldPivotOtherCoordinate

/-! A live discrepancy needs two different quantified coordinates and an
atomic use of the older coordinate at or below the newer one's child.  The
two portions leading through the older write have the *correct combined sign*. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
variable {w B C T q x α X A V E U D W P r u v b e : M.Domain}

set_option maxHeartbeats 4800000 in
theorem gh_hold_write_and_read (hw : M.IsOmega w) (orig : GhHullMap Z w T B C e)
    (tt : M.TransitiveSet T) (rt : Rd_closed_d T) (tb : M.TransitiveSet B)
    (rb : Rd_closed_d B) (rc : Rd_closed_d C) (base : GhCutFrame Z B w q x α X A)
    (first : GhCutFrame Z C w q x α V E) (top : GhCutFrame Z T w q x α W P)
    (live : GhHoldLive Z e w q x α V U W E D P r u v b) :
    ∃ m F k g d i j n z z₀ row, GhExitTape Z w q x α V m F k g ∧ GhNegReach Z w V F k g r u ∧
      M.mem r m ∧ Rd_entry_d r d F ∧ Sop_d J 3 d i j ∧ M.mem j r ∧ M.mem n w ∧ n ≠ i ∧
      (row = j ∨ M.mem row j) ∧ GhPivotAtomicRead Z F row n ∧ M.mem z V ∧
      Rd_entry_d n z u ∧ Rd_entry_d z z₀ e ∧ z ≠ z₀ ∧ ¬ M.mem z B ∧
      GhHoldPriorWrite Z w V E F m k g n z r u := by
  obtain ⟨m,F,k,g,d,i,j,n,z,z₀,tape,reach,rm,rd,op,jr,nw,ni,⟨row,le,reads⟩,zv,nz,ez,ne,out⟩ :=
    gh_hold_live_other_coordinate Z hw orig tt rt tb (gh_hold_domain Z base).1 first top live
  exact ⟨m,F,k,g,d,i,j,n,z,z₀,row,tape,reach,rm,rd,op,jr,nw,ni,le,reads,zv,nz,ez,ne,out,
    gh_hold_unfixed_origin Z hw tb rb base orig.1 rc first tape reach nz out⟩

/-- A syntactic obstruction only. The reader lies at or below the child in
the program numbering; this is not by itself a subformula-path claim. -/
def GhHoldCrossedBinders (m F k r : M.Domain) : Prop :=
  ∃ s c l n d i j row, M.mem s m ∧ M.mem r s ∧ (M.mem s k ∨ s = k) ∧
    Rd_entry_d s c F ∧ Sop_d J 3 c n l ∧ M.mem l s ∧
    Rd_entry_d r d F ∧ Sop_d J 3 d i j ∧ M.mem j r ∧ n ≠ i ∧
    (row = j ∨ M.mem row j) ∧ GhPivotAtomicRead Z F row n

set_option maxHeartbeats 4200000 in
theorem gh_hold_drop_without_crossing (hw : M.IsOmega w) (orig : GhHullMap Z w T B C e)
    (tt : M.TransitiveSet T) (rt : Rd_closed_d T) (tb : M.TransitiveSet B)
    (rb : Rd_closed_d B) (rc : Rd_closed_d C) (base : GhCutFrame Z B w q x α X A)
    (first : GhCutFrame Z C w q x α V E) (top : GhCutFrame Z T w q x α W P)
    (uw : M.MemberSubset U W) (hit : GhHoldAt Z w q x α V U E D r u v b)
    (plain : ∀ m F k g, GhExitTape Z w q x α V m F k g → ¬ GhHoldCrossedBinders Z m F k r) :
    GhHoldDrop Z w q x α V U W E D P r u := by
  rcases gh_hold_live_child Z hw orig rc tt rt tb rb base first top uw hit with drop|live
  · exact drop
  obtain ⟨m,F,k,g,d,i,j,n,z,z₀,row,tape,_,_,rd,op,jr,_,ni,le,reads,_,_,_,_,_,prior⟩ :=
    gh_hold_write_and_read Z hw orig tt rt tb rb rc base first top live
  obtain ⟨s,a,c,l,b',⟨rs,sm,_,sk,edge,ex,ls,_,_,_⟩,_⟩ := prior
  exact (plain m F k g tape ⟨s,c,l,n,d,i,j,row,sm,rs,sk,edge,ex,ls,rd,op,jr,ni,le,reads⟩).elim

#print axioms gh_hold_write_and_read
#print axioms gh_hold_drop_without_crossing
end UltimateL.Intro.RankMarker
