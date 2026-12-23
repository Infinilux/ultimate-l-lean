import UltimateL_WoodinGHHoldPivotCopies
import UltimateL_WoodinGHPivotAtomicSupport

/-! At a live child, overwriting the existential coordinate by the same rival
has not removed the disagreement. A different old coordinate that occurs
at a membership/equality test at or below the child is moved.
Once it is chosen upstairs it is moved by every coherent factor: it does not
have to be reselected after seeing the challenge. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {w B C N T Y q x α V E U D W P r u v b e : M.Domain}

/-- A moved value and its fixed ambient image have a unique intermediate
value. If the return leg fixes the old literal value, this intermediate
value is already different, not merely moved later by the return leg. -/
theorem gh_pivot_moved_factor {k h z z₀ : M.Domain}
    (src : GhHullMap Z w N B C k) (back : GhHullMap Z w T Y N h)
    (orig : GhHullMap Z w T B C e)
    (comm : ∀ a d s, Rd_entry_d a d k → Rd_entry_d d s h → Rd_entry_d a s e)
    (fz : Rd_entry_d z z h) (ez : Rd_entry_d z z₀ e) (ne : z ≠ z₀) :
    ∃ t, Rd_entry_d z t k ∧ Rd_entry_d t z₀ h ∧ z ≠ t := by
  have fk := (gh_echo_elem_inj Z (show GhEchoElem Z w C N k from src.2.2.2.2)).1
  have fh := (gh_echo_elem_inj Z (show GhEchoElem Z w N T h from back.2.2.2.2)).1
  have fe := (gh_echo_elem_inj Z (show GhEchoElem Z w C T e from orig.2.2.2.2)).1
  obtain ⟨t,tn,zk⟩ := fk.2.2 z (fe.input_mem_of_pairMember ez)
  obtain ⟨s,_,ht⟩ := fh.2.2 t tn
  have htz : Rd_entry_d t z₀ h := (fe.1.2 z s z₀ (comm z t s zk ht) ez) ▸ ht
  refine ⟨t,zk,htz,?_⟩
  intro eq
  subst t
  exact ne (fh.1.2 z z z₀ fz htz)

set_option maxHeartbeats 5100000 in
theorem gh_hold_live_other_coordinate (hw : M.IsOmega w)
    (orig : GhHullMap Z w T B C e) (tt : M.TransitiveSet T) (rt : Rd_closed_d T)
    (tb : M.TransitiveSet B) (wb : M.mem w B)
    (first : GhCutFrame Z C w q x α V E) (top : GhCutFrame Z T w q x α W P)
    (live : GhHoldLive Z e w q x α V U W E D P r u v b) :
    ∃ m F l g d i j n z z₀, GhExitTape Z w q x α V m F l g ∧
      GhNegReach Z w V F l g r u ∧ M.mem r m ∧ Rd_entry_d r d F ∧ Sop_d J 3 d i j ∧ M.mem j r ∧
      M.mem n w ∧ n ≠ i ∧
      (∃ row, (row = j ∨ M.mem row j) ∧ GhPivotAtomicRead Z F row n) ∧
      M.mem z V ∧ Rd_entry_d n z u ∧ Rd_entry_d z z₀ e ∧ z ≠ z₀ ∧ ¬ M.mem z B := by
  classical
  obtain ⟨m,F,l,g,c,a,t,S,R,S₀,H,G,H₀,tape,_,_,_,_,_,ev₀,rm,ue,reach,
    d,i,j,u₀,b₀,rd,op,_,jr,eu,_,_,_,bp,b₀p,up,up₀,_,pos,neg⟩ := live
  obtain ⟨_,_,vc,_,sc⟩ := gh_hold_domain Z first
  obtain ⟨wt,_,wtgt,_,st⟩ := gh_hold_domain Z top
  have fu := (sc.2 u (orig.1 E sc.1 u ue)).mp ue
  obtain ⟨_,_,_,_,mc,mt,emb⟩ := orig.2.2.2.2
  have pr : Sfm_d J w m F := by
    obtain ⟨z',p',t',e',a',s',n',f',pt,pq,sc',_,_,_,_,_,_,program⟩ := tape
    exact program.2.1
  have jm := pr.2.1.1.transitive r rm j jr
  have stable := gh_move_stable Z tt rt wt wtgt st
  have move (n) (nw : M.mem n w) (z) (zv : M.mem z V) (nz : Rd_entry_d n z u) :
      ∃ z₀, Rd_entry_d z z₀ e ∧ Rd_entry_d n z₀ u₀ := by
    obtain ⟨z₀,_,ez⟩ := emb.1.1.2.2 z (orig.1 V vc z zv)
    have nn := orig.2.2.2.1 n (tb w wb n nw)
    exact ⟨z₀,ez,(emb.entry_l Z hw orig.1 tt mc mt nn ez eu).mp nz⟩
  obtain ⟨n,z,z₀,nw,ni,occ,zv,nz,ez,ne⟩ :=
    gh_pivot_atomic_value Z hw pr jm ev₀ stable bp b₀p fu move up up₀ pos neg
  have outside : ¬ M.mem z B := fun zb => ne
    (emb.1.1.1.2 z z z₀ (orig.2.2.2.1 z zb) ez)
  exact ⟨m,F,l,g,d,i,j,n,z,z₀,tape,reach,rm,rd,op,jr,nw,ni,occ,zv,nz,ez,ne,outside⟩

set_option maxHeartbeats 5100000 in
theorem gh_hold_pivot_other_coordinate (φ : Formula 1 2) (hw : M.IsOmega w)
    (orig : GhHullMap Z w T B C e) (tt : M.TransitiveSet T) (rt : Rd_closed_d T)
    (tb : M.TransitiveSet B) (wb : M.mem w B)
    (ty : M.TransitiveSet Y) (cy : M.mem C Y)
    (first : GhCutFrame Z C w q x α V E) (top : GhCutFrame Z T w q x α W P)
    (live : GhHoldLive Z e w q x α V U W E D P r u v b)
    (copies : GhHoldPivotCopies Z φ w B C T Y q x α V E U D r u v b e) :
    ∃ m F l g d i j n z z₀, GhExitTape Z w q x α V m F l g ∧
      GhNegReach Z w V F l g r u ∧ M.mem r m ∧ Rd_entry_d r d F ∧ Sop_d J 3 d i j ∧ M.mem j r ∧
      M.mem n w ∧ n ≠ i ∧
      (∃ row, (row = j ∨ M.mem row j) ∧ GhPivotAtomicRead Z F row n) ∧
      M.mem z V ∧ Rd_entry_d n z u ∧ Rd_entry_d z z₀ e ∧ z ≠ z₀ ∧ ¬ M.mem z B ∧
      ∀ a, Kh_counted_d w a → ∃ N k h W' P' t,
        Kh_counted_d w N ∧ M.mem a N ∧ M.mem Y N ∧
        GhHullMap Z w N B C k ∧ GhHullMap Z w T Y N h ∧
        (∀ s d s₀, Rd_entry_d s d k → Rd_entry_d d s₀ h → Rd_entry_d s s₀ e) ∧
        Rd_closed_d N ∧ GhCutFrame Z N w q x α W' P' ∧ GhMovePoint (M:=M) φ N q x ∧
        GhHoldLive Z k w q x α V U W' E D P' r u v b ∧
        Rd_entry_d z t k ∧ Rd_entry_d t z₀ h ∧ z ≠ t := by
  obtain ⟨m,F,l,g,d,i,j,n,z,z₀,tape,reach,rm,rd,op,jr,nw,ni,occ,zv,nz,ez,ne,outside⟩ :=
    gh_hold_live_other_coordinate Z hw orig tt rt tb wb first top live
  refine ⟨m,F,l,g,d,i,j,n,z,z₀,tape,reach,rm,rd,op,jr,nw,ni,occ,zv,nz,ez,ne,outside,?_⟩
  intro a ah
  obtain ⟨N,k,h,W',P',nh,an,yn,src,back,comm,rn,frame,test,lv⟩ := copies a ah
  have zc := orig.1 V (gh_hold_domain Z first).2.2.1 z zv
  obtain ⟨t,kt,ht,moved⟩ := gh_pivot_moved_factor Z src back orig comm
    (back.2.2.2.1 z (ty C cy z zc)) ez ne
  exact ⟨N,k,h,W',P',t,nh,an,yn,src,back,comm,rn,frame,test,lv,kt,ht,moved⟩

#print axioms gh_pivot_moved_factor
#print axioms gh_hold_live_other_coordinate
#print axioms gh_hold_pivot_other_coordinate
end UltimateL.Intro.RankMarker
