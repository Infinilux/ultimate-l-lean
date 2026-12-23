import UltimateL_WoodinGHTruthReach
import UltimateL_WoodinGHHoldPriorWrite

/-! Track the last write of a *particular value* on a truth-guided run.
The suffix only traverses actual evaluator disagreements, and is forbidden
to rebind the named coordinate, even by writing the same value again. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w U R D V S E F m k g r u n z : M.Domain}

set_option maxHeartbeats 4500000 in
set_predicate GhTruthKeptEdge / ghTruthKeptEdge_m (w U R D V S E F m n z r u l b) in M using J, Z, Z.1 :=
  ⟪GhTruthEdge(w,U,R,D,V,S,E,F,m,r,u,l,b) ∧ rd_entry0_sat_l(n,z,u) ∧ rd_entry0_sat_l(n,z,b) ∧
    ∃ d i j, rd_entry0_sat_l(r,d,F) ∧ (gh_nor_edge_read(d,i,j) ∨ (gh_ex_edge_read(d,i,j) ∧ ¬GhEqual(i,n)))⟫

set_option maxHeartbeats 4500000 in
set_predicate GhTruthKeptTail / ghTruthKeptTail_m (w U R D V S E F m n z l b r u) in M using J, Z, Z.1 :=
  ⟪rd_entry0_sat_l(n,z,b) ∧ rd_entry0_sat_l(n,z,u) ∧ ∀ A, rd_entry0_sat_l(l,b,A) →
    (∀ i f j t, rd_entry0_sat_l(i,f,A) → GhTruthKeptEdge(w,U,R,D,V,S,E,F,m,n,z,i,f,j,t) →
      rd_entry0_sat_l(j,t,A)) → rd_entry0_sat_l(r,u,A)⟫

private theorem gh_truth_kept_seed (hit : Rd_entry_d n z u) :
    GhTruthKeptTail Z w U R D V S E F m n z r u r u :=
  ⟨hit,hit,fun _ start _ => start⟩

private theorem gh_truth_kept_follow {l b j a : M.Domain}
    (old : GhTruthKeptTail Z w U R D V S E F m n z l b r u)
    (next : GhTruthKeptEdge Z w U R D V S E F m n z r u j a) :
    GhTruthKeptTail Z w U R D V S E F m n z l b j a :=
  ⟨old.1,next.2.2.1,fun A start closed => closed r u j a (old.2.2 A start closed) next⟩

set_option maxHeartbeats 5800000 in
set_predicate GhTruthLastWrite / ghTruthLastWrite_m (w U R D V S E F m k g n z r u) in M using J, Z, Z.1 :=
  ⟪∃ s a c l b, GhHoldWriteStep(w,U,D,F,m,k,n,z,r,s,a,c,l,b) ∧
    GhTruthReach(w,U,R,D,V,S,E,F,m,k,g,s,a) ∧ GhTruthEdge(w,U,R,D,V,S,E,F,m,s,a,l,b) ∧
    GhTruthKeptTail(w,U,R,D,V,S,E,F,m,n,z,l,b,r,u)⟫

set_option maxHeartbeats 6500000 in
theorem gh_truth_last_write (pr : Sfm_d J w m F) (start : ¬ Rd_entry_d n z g)
    (reach : GhTruthReach Z w U R D V S E F m k g r u) (hit : Rd_entry_d n z u) :
    GhTruthLastWrite Z w U R D V S E F m k g n z r u := by
  obtain ⟨T,prod⟩ := KP.kprod_exists_l K m D
  obtainₛ A,sep := ⟪p ∈ T | ∀ j a, kpair0_sat_l(p,j,a) →
    (j ∈ k ∨ GhEqual(j,k)) ∧ GhTruthReach(w,U,R,D,V,S,E,F,m,k,g,j,a) ∧
    (rd_entry0_sat_l(n,z,a) → GhTruthLastWrite(w,U,R,D,V,S,E,F,m,k,g,n,z,j,a))⟫ using J
  have read j a := gh_truth_read Z (r:=j) (u:=a) prod sep
  obtain ⟨km,gd,root,_,_,_,path⟩ := reach
  have seed := (read k g).mpr ⟨km,gd,.inr rfl,gh_truth_start Z km gd root,fun nz => (start nz).elim⟩
  have bound {j l : M.Domain} (jk : M.mem j k ∨ j = k) (lj : M.mem l j) : M.mem l k ∨ l = k :=
    .inl (jk.elim (fun lt => (pr.2.1.1.mem km).transitive j lt l lj) (fun e => e ▸ lj))
  have carry {j a l b : M.Domain} (lj : M.mem l j)
      (step : GhTruthKeptEdge Z w U R D V S E F m n z j a l b)
      (old : GhTruthLastWrite Z w U R D V S E F m k g n z j a) :
      GhTruthLastWrite Z w U R D V S E F m k g n z l b := by
    obtain ⟨s,v,c,d,t,ed,first,write,tail⟩ := old
    exact ⟨s,v,c,d,t,⟨(pr.2.1.1.mem ed.2.1).transitive j ed.1 l lj,ed.2⟩,first,write,
      gh_truth_kept_follow Z tail step⟩
  have close j a l b (prev : Rd_entry_d j a A) (edge : GhTruthEdge Z w U R D V S E F m j a l b) :
      Rd_entry_d l b A := by
    obtain ⟨_,_,jk,first,past⟩ := (read j a).mp prev
    have saved := edge
    have last := gh_truth_follow Z first edge
    obtain ⟨jm,ad,lm,lj,bd,c,i,p,rd,forms⟩ := edge
    refine (read l b).mpr ⟨lm,bd,bound jk lj,last,?_⟩
    intro nb
    rcases forms with ⟨op,_,_,_,beq,_⟩|⟨op,iw,leq,⟨y,yu,upd⟩,_⟩
    · subst b
      exact carry lj ⟨saved,nb,nb,c,i,p,rd,.inl op⟩ (past nb)
    subst p
    by_cases same : i = n
    · subst i
      have eq : z = y := ((upd.2 n z).mp nb).elim And.right (fun h => (h.1 rfl).elim)
      subst y
      exact ⟨j,a,c,l,b,⟨lj,jm,ad,jk,rd,op,lj,iw,yu,upd⟩,first,saved,gh_truth_kept_seed Z nb⟩
    have na := ((upd.2 n z).mp nb).elim (fun h => (same h.1.symm).elim) And.right
    exact carry lj ⟨saved,na,nb,c,i,l,rd,.inr ⟨op,same⟩⟩ (past na)
  exact ((read r u).mp (path A seed close)).2.2.2.2 hit

/- For the original decoder tape, a value outside its base cannot already
occur in the filled initial environment. The earlier writer and its
no-rewrite suffix are part of the actual truth-guided relation. -/
set_option maxHeartbeats 3000000 in
theorem gh_truth_last_write_of_outside {B q x α X A : M.Domain}
    (hw : M.IsOmega w) (tb : M.TransitiveSet B) (rb : Rd_closed_d B)
    (base : GhCutFrame Z B w q x α X A) (tape : GhExitTape Z w q x α U m F k g)
    (reach : GhTruthReach Z w U R D V S E F m k g r u)
    (hit : Rd_entry_d n z u) (outside : ¬ M.mem z B) :
    GhTruthLastWrite Z w U R D V S E F m k g n z r u := by
  have gb := (gh_hold_tape_start Z hw tb rb base tape).1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,program⟩ := tape
  exact gh_truth_last_write Z program.2.1 (fun h => outside (rd_entry_transitive_l tb gb h).2) reach hit

#print axioms gh_truth_last_write
#print axioms gh_truth_last_write_of_outside
end UltimateL.Intro.RankMarker
