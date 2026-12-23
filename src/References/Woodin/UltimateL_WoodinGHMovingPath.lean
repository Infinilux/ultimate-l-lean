import UltimateL_WoodinGHMovingEdge

/-! Internal reachability with two assignments. Pull back an arbitrary
target relation on triples to prove transport, without induction on an
externally finite list or any comparison map between the two answers. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax
variable {w R A B C T H X Y D E L P Q S G F a b c d f g h i j k m n p q r s t u v x y z : M.Domain}
variable (hw : M.IsOmega w) (dc : Dc_d J w)
variable (φ : Formula 1 2) (cl : φ.FreeClosed)

variable {α β U V W e o l B' C' D' E' F' G' H' R' S' V' b' c' d' g' k' s' u' v' x' y' z' : M.Domain}

variable {U' u₁ v₁ h' l' o' b₁ c₁ : M.Domain}
variable (left : GhMovingTransport Z w f m F U R D U' R' D')
  (right : GhMovingTransport Z w t m F V S E V' S' E')

set_predicate GhMovingSeen / ghMovingSeen_m (A r u v) in M using J :=
  ⟪∃ p, kpair0_sat_l(p,u,v) ∧ rd_entry0_sat_l(r,p,A)⟫

set_option maxHeartbeats 5700000 in
set_predicate GhMovingPath / ghMovingPath_m (w U R D V S E F m k g h r u v) in M using J, Z, Z.1 :=
  ⟪k ∈ m ∧ g ∈ D ∧ h ∈ E ∧ GhMovingSplit(U,R,D,V,S,E,F,m,k,g,h) ∧
    r ∈ m ∧ u ∈ D ∧ v ∈ E ∧
    (GhMovingSplit(U,R,D,V,S,E,F,m,r,u,v) ∨ GhMovingSplit(V,S,E,U,R,D,F,m,r,v,u)) ∧
    ∀ A, GhMovingSeen(A,k,g,h) →
      (∀ i a b j c d, GhMovingSeen(A,i,a,b) → GhMovingEdge(w,U,R,D,V,S,E,F,m,i,a,b,j,c,d) →
        GhMovingSeen(A,j,c,d)) → GhMovingSeen(A,r,u,v)⟫

theorem gh_moving_start (km : M.mem k m) (gd : M.mem g D) (he : M.mem h E)
    (split : GhMovingSplit Z U R D V S E F m k g h) :
    GhMovingPath Z w U R D V S E F m k g h k g h :=
  ⟨km,gd,he,split,km,gd,he,.inl split,fun _ seed _ => seed⟩

theorem gh_moving_follow (path : GhMovingPath Z w U R D V S E F m k g h r u v)
    (edge : GhMovingEdge Z w U R D V S E F m r u v l b c) :
    M.mem l r ∧ GhMovingPath Z w U R D V S E F m k g h l b c := by
  obtain ⟨km,gd,he,split,_,_,_,_,walk⟩ := path
  have save := edge
  obtain ⟨_,_,_,lm,lr,bd,ce,_,_,_,_,step⟩ := edge
  refine ⟨lr,km,gd,he,split,lm,bd,ce,?_,fun A start closed =>
    closed r u v l b c (walk A start closed) save⟩
  rcases step with ⟨_,_,_,_,_,_,⟨_,neg⟩|⟨_,pos⟩⟩ | ⟨_,_,_,_,_,⟨_,pos⟩|⟨_,neg⟩⟩
  · exact .inr neg
  · exact .inl pos
  · exact .inl pos
  · exact .inr neg

include Z in
set_option maxHeartbeats 2400000 in
theorem gh_moving_pull (m D E f t A : M.Domain) :
    ∃ L, ∀ i a b, GhMovingSeen (M:=M) L i a b ↔ M.mem i m ∧ M.mem a D ∧ M.mem b E ∧
      ∃ c d, Rd_entry_d a c f ∧ Rd_entry_d b d t ∧ GhMovingSeen (M:=M) A i c d := by
  obtain ⟨P,prod⟩ := KP.kprod_exists_l K D E
  obtain ⟨Q,trip⟩ := KP.kprod_exists_l K m P
  obtainₛ L,sep := ⟪z ∈ Q | ∀ i p, kpair0_sat_l(z,i,p) →
    ∃ a b, kpair0_sat_l(p,a,b) ∧ ∃ c d, rd_entry0_sat_l(a,c,f) ∧ rd_entry0_sat_l(b,d,t) ∧
      ghMovingSeen_sat_l(A,i,c,d)⟫ using J
  have read i p := gh_truth_read Z (r:=i) (u:=p) trip sep
  refine ⟨L,?_⟩
  intro i a b
  constructor
  · rintro ⟨p,ab,entry⟩
    obtain ⟨im,pp,x,y,xy,ext⟩ := (read i p).mp entry
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M ab xy
    obtain ⟨u,ud,v,ve,uv⟩ := (prod p).mp pp
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M ab uv
    exact ⟨im,ud,ve,ext⟩
  rintro ⟨im,ad,be,ext⟩
  obtain ⟨p,ab⟩ := J.total a b
  exact ⟨p,ab,(read i p).mpr ⟨im,(prod p).mpr ⟨a,ad,b,be,ab⟩,a,b,ab,ext⟩⟩

include left right in
set_option maxHeartbeats 4100000 in
theorem gh_moving_path_image (path : GhMovingPath Z w U R D V S E F m k g h r u v)
    (gg : Rd_entry_d g g' f) (hh : Rd_entry_d h h' t) (uu : Rd_entry_d u u' f) (vv : Rd_entry_d v v' t) :
    GhMovingPath Z w U' R' D' V' S' E' F m k g' h' r u' v' := by
  obtain ⟨km,gd,he,start,rm,ud,ve,sign,walk⟩ := path
  refine ⟨km,(left.rows _ km _ gd _ gg).1,(right.rows _ km _ he _ hh).1,
    (gh_moving_split_iff Z left right km gd he gg hh).mp start,rm,
    (left.rows _ rm _ ud _ uu).1,(right.rows _ rm _ ve _ vv).1,
    sign.imp (gh_moving_split_iff Z left right rm ud ve uu vv).mp
      (gh_moving_split_iff Z right left rm ve ud vv uu).mp,?_⟩
  intro A seed closed
  obtain ⟨L,read⟩ := gh_moving_pull Z m D E f t A
  have base := (read k g h).mpr ⟨km,gd,he,g',h',gg,hh,seed⟩
  have next i a b j c d (old : GhMovingSeen (M:=M) L i a b)
      (edge : GhMovingEdge Z w U R D V S E F m i a b j c d) : GhMovingSeen (M:=M) L j c d := by
    obtain ⟨_,_,_,a',b',aa,bb,seen⟩ := (read i a b).mp old
    have cd := edge.2.2.2.2.2.1
    have de := edge.2.2.2.2.2.2.1
    obtain ⟨c',cc⟩ := left.total c cd
    obtain ⟨d',dd⟩ := right.total d de
    exact (read j c d).mpr ⟨edge.2.2.2.1,cd,de,c',d',cc,dd,
      closed i a' b' j c' d' seen (gh_moving_edge_image Z left right edge aa bb cc dd)⟩
  obtain ⟨_,_,_,a,b,ua,vb,yes⟩ := (read r u v).mp (walk L base next)
  obtain rfl := left.single uu ua
  obtain rfl := right.single vv vb
  exact yes

#print axioms gh_moving_start
#print axioms gh_moving_follow
#print axioms gh_moving_pull
#print axioms gh_moving_path_image
end UltimateL.Intro.RankMarker
