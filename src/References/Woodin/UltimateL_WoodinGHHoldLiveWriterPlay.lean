import UltimateL_WoodinGHHoldPivotSync
import UltimateL_WoodinGHTruthLastWrite

/-! Actual earlier write and actual later atom, at opposite sides of the
retained existential. The later state is on a truth-guided path of a pair
of environments in the one true upper evaluator. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

def GhLiveAtomicPlay (w W S P F m j b b₀ n z z₀ : M.Domain) : Prop :=
  ∃ Q A l c d,
    (∀ s t, Rd_entry_d s t Q ↔ M.mem s W ∧ M.mem t W ∧ s = t) ∧
    (∀ s t, Rd_entry_d s t A ↔ M.mem s P ∧ M.mem t P ∧ GhPivotRetains (M:=M) b b₀ s t) ∧
    GhPivotGameReach Z w W S P F m Q A j b b₀ l c d ∧ GhPivotAtomicRead Z F l n ∧
    Rd_entry_d n z c ∧ Rd_entry_d n z₀ d

variable {w B C T q x α X A V E U D W P r u v b e : M.Domain}

set_option maxHeartbeats 6800000 in
theorem gh_hold_live_writer_play (hw : M.IsOmega w)
    (orig : GhHullMap Z w T B C e) (tt : M.TransitiveSet T) (rt : Rd_closed_d T)
    (tb : M.TransitiveSet B) (rb : Rd_closed_d B) (rc : Rd_closed_d C)
    (base : GhCutFrame Z B w q x α X A) (first : GhCutFrame Z C w q x α V E)
    (top : GhCutFrame Z T w q x α W P)
    (live : GhHoldLive Z e w q x α V U W E D P r u v b) :
    ∃ m F k g d i j S u₀ b₀ n z z₀, GhExitTape Z w q x α V m F k g ∧
      GhNegReach Z w V F k g r u ∧ M.mem r m ∧ Rd_entry_d r d F ∧
      Sop_d J 3 d i j ∧ M.mem j r ∧ Rd_entry_d u u₀ e ∧ Senv_update_d J u i v b ∧
      Senv_update_d J u₀ i v b₀ ∧ Ssat_d J W S P F m j b ∧ ¬Ssat_d J W S P F m j b₀ ∧
      M.mem n w ∧ n ≠ i ∧ M.mem z V ∧ Rd_entry_d n z u ∧ Rd_entry_d z z₀ e ∧
      z ≠ z₀ ∧ ¬M.mem z B ∧ GhHoldPriorWrite Z w V E F m k g n z r u ∧
      GhLiveAtomicPlay Z w W S P F m j b b₀ n z z₀ ∧
      (∀ R R', GhTruthReach Z w V R E U R' D F m k g r u →
        GhTruthLastWrite Z w V R E U R' D F m k g n z r u) := by
  classical
  obtain ⟨m,F,k,g,vf,uf,wf,vs,us,S,vh,uh,H,tape,_,_,_,_,_,ev,rm,ue,reach,
    inst,i,j,u₀,b₀,rd,op,_,jr,eu,_,_,_,bp,b₀p,up,up₀,_,pos,neg⟩ := live
  obtain ⟨_,_,vc,_,sc⟩ := gh_hold_domain Z first
  obtain ⟨wt,_,wtgt,_,st⟩ := gh_hold_domain Z top
  have fu := (sc.2 u (orig.1 E sc.1 u ue)).mp ue
  have stable := gh_move_stable Z tt rt wt wtgt st
  have fb₀ := (stable b₀ b₀p).1
  have pr : Sfm_d J w m F := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,program⟩ := tape
    exact program.2.1
  have jm := pr.2.1.1.transitive r rm j jr
  obtain ⟨Q,G,l,c,d,n,z,z₀,diag,corr,play,atom,nw,lc,ld,ne,nzb,nzb₀⟩ :=
    gh_pivot_sync_atomic Z pr ev stable jm bp b₀p (fun eq => neg (eq.mp pos))
  have ni : n ≠ i := by
    intro eq
    have zv : z = v := ((up.2 n z).mp nzb).elim And.right (fun h => (h.1 eq).elim)
    have zv₀ : z₀ = v := ((up₀.2 n z₀).mp nzb₀).elim And.right (fun h => (h.1 eq).elim)
    exact ne (zv.trans zv₀.symm)
  have nz : Rd_entry_d n z u := ((up.2 n z).mp nzb).elim (fun h => (ni h.1).elim) And.right
  have zv := fu.output_mem_of_pairMember nz
  obtain ⟨_,_,_,_,mc,mt,emb⟩ := orig.2.2.2.2
  obtain ⟨t,_,zt⟩ := emb.1.1.2.2 z (orig.1 V vc z zv)
  have nn := orig.2.2.2.1 n (tb w (gh_hold_domain Z base).1 n nw)
  have nt := (emb.entry_l Z hw orig.1 tt mc mt nn zt eu).mp nz
  obtain rfl := fb₀.1.2 n t z₀ ((up₀.2 n t).mpr (.inr ⟨ni,nt⟩)) nzb₀
  have outside : ¬M.mem z B := fun zb => ne (emb.1.1.1.2 z z _ (orig.2.2.2.1 z zb) zt)
  exact ⟨m,F,k,g,inst,i,j,S,u₀,b₀,n,z,_,tape,reach,rm,rd,op,jr,eu,up,up₀,pos,neg,
    nw,ni,zv,nz,zt,ne,outside,gh_hold_unfixed_origin Z hw tb rb base orig.1 rc first tape reach nz outside,
    ⟨Q,G,l,c,d,diag,corr,play,atom,lc,ld⟩,
    fun _ _ actual => gh_truth_last_write_of_outside Z hw tb rb base tape actual nz outside⟩

#print axioms gh_hold_live_writer_play
end UltimateL.Intro.RankMarker
