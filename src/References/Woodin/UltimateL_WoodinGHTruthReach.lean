import UltimateL_WoodinGHAnchoredRankExit

/-! Truth-guided reachability for the internal ordinal decoder. The sign
is read from the two rows at a single pair (instruction, assignment).
Only the original carrier supplies values on a continuing existential edge.
The terminal witness outside that carrier is handled separately. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w U R D V S E m F k g r u l h v b c a G H : M.Domain}

/-- The first evaluator accepts the row and the second rejects it.
Interchanging the evaluator triples expresses the other sign. -/
set_predicate GhRowSplit / ghRowSplit_m (U R D V S E F m r u) in M using J :=
  ⟪Ssat_d(U,R,D,F,m,r,u) ∧ ¬ Ssat_d(V,S,E,F,m,r,u)⟫

set_option maxHeartbeats 5000000 in
/-- A strict edge of this tape, including the two *actual* disagreements.
NOR keeps the environment and reverses the sign. An existential keeps the
sign and follows a successful update in the accepting evaluator. -/
set_predicate GhTruthEdge / ghTruthEdge_m (w U R D V S E F m r u l h) in M using J, Z, Z.1 :=
  ⟪r ∈ m ∧ u ∈ D ∧ l ∈ m ∧ l ∈ r ∧ h ∈ D ∧ ∃ d i j, rd_entry0_sat_l(r,d,F) ∧
    ((gh_nor_edge_read(d,i,j) ∧ i ∈ r ∧ j ∈ r ∧
      (Formula.satisfies_extensionalEq_iff_eq(l,i) ∨ Formula.satisfies_extensionalEq_iff_eq(l,j)) ∧
      Formula.satisfies_extensionalEq_iff_eq(h,u) ∧
      ((GhRowSplit(U,R,D,V,S,E,F,m,r,u) ∧ GhRowSplit(V,S,E,U,R,D,F,m,l,h)) ∨
       (GhRowSplit(V,S,E,U,R,D,F,m,r,u) ∧ GhRowSplit(U,R,D,V,S,E,F,m,l,h)))) ∨
     (gh_ex_edge_read(d,i,j) ∧ i ∈ w ∧ Formula.satisfies_extensionalEq_iff_eq(l,j) ∧
      (∃ z ∈ U, Senv_update_d(u,i,z,h)) ∧
      ((GhRowSplit(U,R,D,V,S,E,F,m,r,u) ∧ GhRowSplit(U,R,D,V,S,E,F,m,l,h)) ∨
       (GhRowSplit(V,S,E,U,R,D,F,m,r,u) ∧ GhRowSplit(V,S,E,U,R,D,F,m,l,h)))))⟫

set_option maxHeartbeats 4500000 in
/-- Least closure *inside M*. No recursion over externally standard
instructions, no change of either evaluator or the root assignment. -/
set_predicate GhTruthReach / ghTruthReach_m (w U R D V S E F m k g r u) in M using J, Z, Z.1 :=
  ⟪k ∈ m ∧ g ∈ D ∧ GhRowSplit(U,R,D,V,S,E,F,m,k,g) ∧ r ∈ m ∧ u ∈ D ∧
    (GhRowSplit(U,R,D,V,S,E,F,m,r,u) ∨ GhRowSplit(V,S,E,U,R,D,F,m,r,u)) ∧
    ∀ A, rd_entry0_sat_l(k,g,A) →
      (∀ i f j t, rd_entry0_sat_l(i,f,A) → GhTruthEdge(w,U,R,D,V,S,E,F,m,i,f,j,t) →
        rd_entry0_sat_l(j,t,A)) → rd_entry0_sat_l(r,u,A)⟫

theorem gh_truth_start (km : M.mem k m) (gd : M.mem g D)
    (root : GhRowSplit Z U R D V S E F m k g) :
    GhTruthReach Z w U R D V S E F m k g k g :=
  ⟨km,gd,root,km,gd,.inl root,fun _ seed _ => seed⟩

theorem gh_truth_follow (reach : GhTruthReach Z w U R D V S E F m k g r u)
    (edge : GhTruthEdge Z w U R D V S E F m r u l h) :
    GhTruthReach Z w U R D V S E F m k g l h := by
  obtain ⟨km,gd,root,_,_,_,path⟩ := reach
  have saved := edge
  obtain ⟨_,_,lm,_,hd,_,_,_,_,step⟩ := edge
  refine ⟨km,gd,root,lm,hd,?_,fun A seed closed =>
    closed r u l h (path A seed closed) saved⟩
  rcases step with ⟨_,_,_,_,_,⟨_,neg⟩|⟨_,pos⟩⟩ | ⟨_,_,_,_,⟨_,pos⟩|⟨_,neg⟩⟩
  · exact .inr neg
  · exact .inl pos
  · exact .inl pos
  · exact .inr neg

include Z in
/-- Read a separated subset of the internal product as a binary relation. -/
theorem gh_truth_read {A T : M.Domain} {Q : M.Domain → M.Domain → Prop}
    (prod : ∀ p, M.mem p T ↔ ∃ i, M.mem i m ∧ ∃ f, M.mem f D ∧ KPair_d M p i f)
    (sep : ∀ p, M.mem p A ↔ M.mem p T ∧ ∀ i f, KPair_d M p i f → Q i f) :
    Rd_entry_d r u A ↔ M.mem r m ∧ M.mem u D ∧ Q r u := by
  constructor
  · rintro ⟨p,pair,pa⟩
    obtain ⟨pt,all⟩ := (sep p).mp pa
    obtain ⟨i,im,f,fd,pair'⟩ := (prod p).mp pt
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair pair'
    exact ⟨im,fd,all _ _ pair⟩
  rintro ⟨rm,ud,ok⟩
  obtain ⟨p,pair⟩ := J.total r u
  refine ⟨p,pair,(sep p).mpr ⟨(prod p).mpr ⟨r,rm,u,ud,pair⟩,?_⟩⟩
  intro i f pair'
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair pair'
  exact ok

set_option maxHeartbeats 4400000 in
/-- Every non-root state has a genuine incoming edge from a reachable
parent. In particular, the assignment cannot be reset at a subformula. -/
theorem gh_truth_predecessor (reach : GhTruthReach Z w U R D V S E F m k g l h) :
    (l = k ∧ h = g) ∨ ∃ r u, GhTruthReach Z w U R D V S E F m k g r u ∧
      GhTruthEdge Z w U R D V S E F m r u l h := by
  obtain ⟨T,prod⟩ := KP.kprod_exists_l K m D
  obtainₛ A,sep := ⟪p ∈ T | ∀ i f, kpair0_sat_l(p,i,f) →
    ghTruthReach_sat_l(w,U,R,D,V,S,E,F,m,k,g,i,f) ∧
    ((i = k ∧ f = g) ∨
      ∃ r u, ghTruthReach_sat_l(w,U,R,D,V,S,E,F,m,k,g,r,u) ∧
      ghTruthEdge_sat_l(w,U,R,D,V,S,E,F,m,r,u,i,f))⟫ using J
  have read i f := gh_truth_read Z (r := i) (u := f) prod sep
  obtain ⟨km,gd,root,_,_,_,path⟩ := reach
  refine ((read l h).mp (path A ((read k g).mpr
    ⟨km,gd,gh_truth_start Z km gd root,.inl ⟨rfl,rfl⟩⟩) ?_)).2.2.2
  intro i f j t old edge
  have prev := ((read i f).mp old).2.2.1
  have next := gh_truth_follow Z prev edge
  exact (read j t).mpr ⟨edge.2.2.1,edge.2.2.2.2.1,next,.inr ⟨i,f,prev,edge⟩⟩

set_option maxHeartbeats 4800000 in
/-- Forgetting the truth tests preserves the *same* signed state, so the
existing syntactic certificate can be supplied without choosing a new exit. -/
theorem gh_truth_syntax (reach : GhTruthReach Z w U R D V S E F m k g r u)
    (neg : GhRowSplit Z V S E U R D F m r u) :
    GhNegReach Z w U F k g r u := by
  intro P N mask seed
  obtain ⟨T,prod⟩ := KP.kprod_exists_l K m D
  obtainₛ A,sep := ⟪p ∈ T | ∀ i f, kpair0_sat_l(p,i,f) →
    (ghRowSplit_sat_l(U,R,D,V,S,E,F,m,i,f) ∧ rd_entry0_sat_l(i,f,P)) ∨
    (ghRowSplit_sat_l(V,S,E,U,R,D,F,m,i,f) ∧ rd_entry0_sat_l(i,f,N))⟫ using J
  have read i f := gh_truth_read Z (r := i) (u := f) prod sep
  obtain ⟨km,gd,root,_,_,_,path⟩ := reach
  have close : ∀ i f j t, Rd_entry_d i f A →
      GhTruthEdge Z w U R D V S E F m i f j t → Rd_entry_d j t A := by
    intro i f j t old edge
    obtain ⟨_,_,jm,ji,td,d,x,y,rd,step⟩ := edge
    have marks := ((read i f).mp old).2.2
    have pos (s : GhRowSplit Z U R D V S E F m i f) : Rd_entry_d i f P :=
      marks.elim And.right fun a => (s.2 a.1.1).elim
    have rev (s : GhRowSplit Z V S E U R D F m i f) : Rd_entry_d i f N :=
      marks.elim (fun a => (s.2 a.1.1).elim) And.right
    refine (read j t).mpr ⟨jm,td,?_⟩
    rcases step with ⟨op,xi,yi,child,eq,sign⟩ | ⟨op,xw,eq,⟨z,zu,up⟩,sign⟩
    · subst t
      have flip := (mask i f d x y rd).1 op xi yi
      rcases sign with ⟨s,n⟩ | ⟨s,p⟩
      · exact .inr ⟨n,child.elim (fun eq => eq.symm ▸ (flip.1 (pos s)).1)
          (fun eq => eq.symm ▸ (flip.1 (pos s)).2)⟩
      exact .inl ⟨p,child.elim (fun eq => eq.symm ▸ (flip.2 (rev s)).1)
        (fun eq => eq.symm ▸ (flip.2 (rev s)).2)⟩
    subst y
    have keep := (mask i f d x j rd).2 op xw ji z zu t up
    exact sign.imp (fun s => ⟨s.2,keep.1 (pos s.1)⟩) (fun s => ⟨s.2,keep.2 (rev s.1)⟩)
  have last := ((read r u).mp (path A ((read k g).mpr ⟨km,gd,.inl ⟨root,seed⟩⟩) close)).2.2
  exact last.elim (fun a => (neg.2 a.1.1).elim) And.right

end UltimateL.Intro.RankMarker
