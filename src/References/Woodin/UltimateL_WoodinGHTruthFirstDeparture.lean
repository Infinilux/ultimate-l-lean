import UltimateL_WoodinGHTruthLastWrite
import UltimateL_WoodinGHHoldNested

/-! When a genuine truth-guided run ends outside the base assignment
space, locate the first departing *step* on a route to that same endpoint.
Its parent assignment is fixed. Its child, the written value, and the
eventual terminal assignment are not identified with that parent. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w U R D V S E F m k g r u B X A : M.Domain}

set_option maxHeartbeats 4800000 in
set_predicate GhTruthFrom / ghTruthFrom_m (w U R D V S E F m l b r u) in M using J, Z, Z.1 :=
  ⟪∀ Q, rd_entry0_sat_l(l,b,Q) →
    (∀ i f j t, rd_entry0_sat_l(i,f,Q) → GhTruthEdge(w,U,R,D,V,S,E,F,m,i,f,j,t) →
      rd_entry0_sat_l(j,t,Q)) → rd_entry0_sat_l(r,u,Q)⟫

set_option maxHeartbeats 4800000 in
set_predicate GhTruthBasePrefix / ghTruthBasePrefix_m (w U R D V S E F m A k g r u) in M using J, Z, Z.1 :=
  ⟪g ∈ A ∧ u ∈ A ∧ ∀ Q, rd_entry0_sat_l(k,g,Q) →
    (∀ i f j t, rd_entry0_sat_l(i,f,Q) → GhTruthEdge(w,U,R,D,V,S,E,F,m,i,f,j,t) →
      t ∈ A → rd_entry0_sat_l(j,t,Q)) → rd_entry0_sat_l(r,u,Q)⟫

set_option maxHeartbeats 6800000 in
set_predicate GhTruthDepartureAt / ghTruthDepartureAt_m
    (w U R D V S E F m k g B X A r u s a c i l z b) in M using J, Z, Z.1 :=
  ⟪s ∈ m ∧ r ∈ s ∧ (r ∈ l ∨ GhEqual(r,l)) ∧ a ∈ A ∧ z ∈ U ∧ ¬z ∈ X ∧ ¬z ∈ B ∧ ¬b ∈ B ∧
    rd_entry0_sat_l(s,c,F) ∧ gh_ex_edge_read(c,i,l) ∧ i ∈ w ∧ l ∈ s ∧ Senv_update_d(a,i,z,b) ∧
    GhTruthBasePrefix(w,U,R,D,V,S,E,F,m,A,k,g,s,a) ∧ GhTruthReach(w,U,R,D,V,S,E,F,m,k,g,s,a) ∧
    GhTruthEdge(w,U,R,D,V,S,E,F,m,s,a,l,b) ∧ GhTruthFrom(w,U,R,D,V,S,E,F,m,l,b,r,u)⟫

set_option maxHeartbeats 4900000 in
set_predicate GhTruthDeparture / ghTruthDeparture_m (w U R D V S E F m k g B X A r u) in M using J, Z, Z.1 :=
  ⟪∃ s a c i l z b, GhTruthDepartureAt(w,U,R,D,V,S,E,F,m,k,g,B,X,A,r,u,s,a,c,i,l,z,b)⟫

set_option maxHeartbeats 7200000 in
theorem gh_truth_first_departure (pr : Sfm_d J w m F) (tb : M.TransitiveSet B)
    (stable : GhStableSpace Z w X A)
    (boundary : ∀ z, M.mem z U → ¬ M.mem z X → ¬ M.mem z B)
    (ga : M.mem g A) (reach : GhTruthReach Z w U R D V S E F m k g r u) (out : ¬M.mem u A) :
    GhTruthDeparture Z w U R D V S E F m k g B X A r u := by
  classical
  obtain ⟨T,prod⟩ := KP.kprod_exists_l K m D
  obtainₛ Q,sep := ⟪p ∈ T | ∀ j h, kpair0_sat_l(p,j,h) →
    GhTruthReach(w,U,R,D,V,S,E,F,m,k,g,j,h) ∧
    (GhTruthBasePrefix(w,U,R,D,V,S,E,F,m,A,k,g,j,h) ∨ GhTruthDeparture(w,U,R,D,V,S,E,F,m,k,g,B,X,A,j,h))⟫ using J
  have read j h := gh_truth_read Z (r:=j) (u:=h) prod sep
  obtain ⟨km,gd,root,_,_,_,path⟩ := reach
  have seed := (read k g).mpr ⟨km,gd,gh_truth_start Z km gd root,.inl ⟨ga,ga,fun _ s _ => s⟩⟩
  have close j h o t (it : Rd_entry_d j h Q) (edge : GhTruthEdge Z w U R D V S E F m j h o t) :
      Rd_entry_d o t Q := by
    obtain ⟨_,_,before,alt⟩ := (read j h).mp it
    have next := gh_truth_follow Z before edge
    have keep := edge
    obtain ⟨jm,hd,om,oj,td,c,i,l,rd,ops⟩ := edge
    refine (read o t).mpr ⟨om,td,next,?_⟩
    rcases alt with oldPath | passed
    · by_cases ta : M.mem t A
      · exact .inl ⟨ga,ta,fun H seed closed => closed j h o t (oldPath.2.2 H seed closed) keep ta⟩
      right
      rcases ops with ⟨_,_,_,_,eq,_⟩ | ⟨op,iw,ol,⟨z,zu,upd⟩,_⟩
      · exact (ta (eq.symm ▸ oldPath.2.1)).elim
      subst l
      have zx : ¬ M.mem z X := fun x => ta ((stable h oldPath.2.1).2 i iw z x t upd)
      have zb := boundary z zu zx
      have nob : ¬ M.mem t B := fun tB => zb
        (rd_entry_transitive_l tb tB ((upd.2 i z).mpr (.inl ⟨rfl,rfl⟩))).2
      exact ⟨j,h,c,i,o,z,t,jm,oj,.inr rfl,oldPath.2.1,zu,zx,zb,nob,rd,op,iw,oj,upd,oldPath,before,
        keep,fun _ seed _ => seed⟩
    right
    obtain ⟨s,a,d,i',l',z,b,sm,js,jl,aa,zu,zx,zb,bb,rd',op,iw,ls,upd,oldPath,pre,write,post⟩ := passed
    have ol : M.mem o l' := jl.elim
      (fun jlt => (pr.2.1.1.mem write.2.2.1).transitive j jlt o oj) (fun eq => eq ▸ oj)
    exact ⟨s,a,d,i',l',z,b,sm,(pr.2.1.1.mem sm).transitive j js o oj,.inl ol,aa,zu,zx,zb,bb,
      rd',op,iw,ls,upd,oldPath,pre,write,fun H seed closed => closed j h o t (post H seed closed) keep⟩
  exact (((read r u).mp (path Q seed close)).2.2.2).resolve_left (fun p => out p.2.1)

set_option maxHeartbeats 3400000 in
theorem gh_truth_fixed_departure {C T q x α e n z : M.Domain} (hw : M.IsOmega w)
    (tb : M.TransitiveSet B) (rb : Rd_closed_d B) (base : GhCutFrame Z B w q x α X A)
    (orig : GhHullMap Z w T B C e) (first : GhCutFrame Z C w q x α U D)
    (tape : GhExitTape Z w q x α U m F k g)
    (reach : GhTruthReach Z w U R D V S E F m k g r u)
    (nz : Rd_entry_d n z u) (outside : ¬ M.mem z B) :
    ∃ s a c i l t b, GhTruthDepartureAt Z w U R D V S E F m k g B X A r u s a c i l t b ∧
      Rd_entry_d a a e := by
  have ga := (gh_hold_tape_start Z hw tb rb base tape).2.1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,program⟩ := tape
  obtain ⟨_,_,stable,out⟩ := gh_hold_nested Z tb rb orig.1 orig.2.2.1 base first
  have ab := (gh_hold_domain Z base).2.2.2.2.1
  have ua : ¬ M.mem u A := fun mem => outside (rd_entry_transitive_l tb (tb A ab u mem) nz).2
  obtain ⟨s,a,c,i,l,t,b,cert⟩ := gh_truth_first_departure Z program.2.1 tb stable out ga reach ua
  exact ⟨s,a,c,i,l,t,b,cert,orig.2.2.2.1 a (tb A ab a cert.2.2.2.1)⟩

#print axioms gh_truth_first_departure
#print axioms gh_truth_fixed_departure
end UltimateL.Intro.RankMarker
