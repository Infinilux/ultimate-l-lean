import UltimateL_WoodinGHTruthFirstDeparture
import UltimateL_WoodinGHHoldLiveWriterPlay
import UltimateL_WoodinGHTruthAnchor

/-! Align the original decoder tape with its live-return copy before
combining actual truth-guided paths. No fixed assignment hypothesis is
made and the first departing write is not identified with the last write. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w B C T q x α X A V E U D W P r u v b e m F k g R S : M.Domain}

set_option maxHeartbeats 3700000 in
theorem gh_exit_tape_align {m' F' k' g' : M.Domain} (hw : M.IsOmega w)
    (a : GhExitTape Z w q x α U m F k g) (a' : GhExitTape Z w q x α V m' F' k' g') :
    m = m' ∧ F = F' ∧ k = k' ∧ g = g' := by
  obtain ⟨z,p,t,d,h,s,o,f,pt,pq,sc,sq,ez,_,par,fill,up,pr⟩ := a
  obtain ⟨z',p',t',d',h',s',o',f',pt',pq',sc',sq',ez',_,par',fill',up',pr'⟩ := a'
  obtain ⟨rfl,rfl⟩ := oc_pair_injective_l J Z pq pq'
  obtain rfl := (oc_pair_injective_l J Z pt pt').2
  obtain rfl := sc_num_injective_l J Z hw sc sc'
  obtain rfl := oc_seq_injective_l J Z hw sq sq'
  obtain rfl := Z.1.eq_of_same_members d d' (fun j => iff_of_false (ez j) (ez' j))
  obtain rfl := Z.1.eq_of_same_members o o' (fun j => (par.2.1 j).trans (par'.2.1 j).symm)
  obtain rfl := senv_fill_unique_l J Z.1 fill fill'
  obtain ⟨rfl,rfl,rfl⟩ := sformula_unique_l J Z.1 pr pr'
  exact ⟨rfl,rfl,rfl,senv_update_unique_l J Z.1 up up'⟩

def GhTruthPivotDeparture (e w B X A V R E U S D W P F m k g r u v b : M.Domain) : Prop :=
  ∃ d i j Y u₀ b₀ n z z₀,
    Rd_entry_d r d F ∧ Sop_d J 3 d i j ∧ M.mem j r ∧ Rd_entry_d u u₀ e ∧
    Senv_update_d J u i v b ∧ Senv_update_d J u₀ i v b₀ ∧
    Ssat_d J W Y P F m j b ∧ ¬Ssat_d J W Y P F m j b₀ ∧
    M.mem n w ∧ n ≠ i ∧ M.mem z V ∧ Rd_entry_d n z u ∧ Rd_entry_d z z₀ e ∧
    z ≠ z₀ ∧ ¬M.mem z B ∧
    GhTruthLastWrite Z w V R E U S D F m k g n z r u ∧
    GhLiveAtomicPlay Z w W Y P F m j b b₀ n z z₀ ∧
    ∃ s a c p l t h, GhTruthDepartureAt Z w V R E U S D F m k g B X A r u s a c p l t h ∧
      Rd_entry_d a a e

set_option maxHeartbeats 6400000 in
theorem gh_truth_pivot_departure (hw : M.IsOmega w)
    (orig : GhHullMap Z w T B C e) (tt : M.TransitiveSet T) (rt : Rd_closed_d T)
    (tb : M.TransitiveSet B) (rb : Rd_closed_d B) (rc : Rd_closed_d C)
    (base : GhCutFrame Z B w q x α X A) (first : GhCutFrame Z C w q x α V E)
    (top : GhCutFrame Z T w q x α W P)
    (atV : GhTruthAt Z w q x α V U E D m F k g R S r u v b)
    (live : GhHoldLive Z e w q x α V U W E D P r u v b) :
    GhTruthPivotDeparture Z e w B X A V R E U S D W P F m k g r u v b := by
  obtain ⟨m',F',k',g',d,i,j,Y,u₀,b₀,n,z,z₀,tape,_,_,rd,op,jr,uu,upd,upd₀,pos,neg,
    nw,ni,zv,nz,zz,ne,out,_,play,last⟩ :=
    gh_hold_live_writer_play Z hw orig tt rt tb rb rc base first top live
  obtain ⟨rfl,rfl,rfl,rfl⟩ := gh_exit_tape_align Z hw atV.1 tape
  exact ⟨d,i,j,Y,u₀,b₀,n,z,z₀,rd,op,jr,uu,upd,upd₀,pos,neg,nw,ni,zv,nz,zz,ne,out,
    last R S atV.2.2.1,play,gh_truth_fixed_departure Z hw tb rb base orig first tape atV.2.2.1 nz out⟩

set_option maxHeartbeats 6800000 in
theorem gh_truth_drop_or_departure {N y β : M.Domain} (hw : M.IsOmega w)
    (orig : GhHullMap Z w T B C e) (tt : M.TransitiveSet T) (rt : Rd_closed_d T)
    (tb : M.TransitiveSet B) (rb : Rd_closed_d B) (rc : Rd_closed_d C)
    (tn : M.TransitiveSet N) (rn : Rd_closed_d N) (cn : M.MemberSubset C N)
    (base : GhCutFrame Z B w q x α X A) (first : GhCutFrame Z C w q x α V E)
    (rival : GhCutFrame Z N w q y β U D) (top : GhCutFrame Z T w q x α W P)
    (ne : y ≠ x) (uw : M.MemberSubset U W) :
    ∃ m F k g R S r u v b, M.mem r w ∧ M.mem u E ∧ ¬M.mem v C ∧
      GhTruthAt Z w q x α V U E D m F k g R S r u v b ∧
      (GhHoldDrop Z w q x α V U W E D P r u ∨
       GhTruthPivotDeparture Z e w B X A V R E U S D W P F m k g r u v b) := by
  obtain ⟨m,F,k,g,R,S,r,u,v,b,rw,ue,vc,a,h⟩ :=
    gh_truth_anchor Z hw orig.1 rc tn rn cn first rival ne
  refine ⟨m,F,k,g,R,S,r,u,v,b,rw,ue,vc,a,?_⟩
  exact (gh_hold_live_child Z hw orig rc tt rt tb rb base first top uw h).imp_right
    (gh_truth_pivot_departure Z hw orig tt rt tb rb rc base first top a)

#print axioms gh_exit_tape_align
#print axioms gh_truth_pivot_departure
#print axioms gh_truth_drop_or_departure
end UltimateL.Intro.RankMarker
