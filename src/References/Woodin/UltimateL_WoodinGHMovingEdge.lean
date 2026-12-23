import UltimateL_WoodinGHMovingTransport

/-! Transport a strict signed edge between two independently moving
computations. A write on the accepting side uses the actual successful
value. The other write is the given reply on that side. -/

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

set_option maxHeartbeats 7000000 in
set_predicate GhMovingEdge / ghMovingEdge_m (w U R D V S E F m r u v l b c) in M using J, Z, Z.1 :=
  ⟪r ∈ m ∧ u ∈ D ∧ v ∈ E ∧ l ∈ m ∧ l ∈ r ∧ b ∈ D ∧ c ∈ E ∧
    ∃ d i j, rd_entry0_sat_l(r,d,F) ∧
    ((gh_nor_edge_read(d,i,j) ∧ i ∈ r ∧ j ∈ r ∧
      (Formula.satisfies_extensionalEq_iff_eq(l,i) ∨ Formula.satisfies_extensionalEq_iff_eq(l,j)) ∧
      Formula.satisfies_extensionalEq_iff_eq(b,u) ∧ Formula.satisfies_extensionalEq_iff_eq(c,v) ∧
      ((GhMovingSplit(U,R,D,V,S,E,F,m,r,u,v) ∧ GhMovingSplit(V,S,E,U,R,D,F,m,l,c,b)) ∨
       (GhMovingSplit(V,S,E,U,R,D,F,m,r,v,u) ∧ GhMovingSplit(U,R,D,V,S,E,F,m,l,b,c)))) ∨
     (gh_ex_edge_read(d,i,j) ∧ i ∈ w ∧ Formula.satisfies_extensionalEq_iff_eq(l,j) ∧
      (∃ z ∈ U, Senv_update_d(u,i,z,b)) ∧ (∃ y ∈ V, Senv_update_d(v,i,y,c)) ∧
      ((GhMovingSplit(U,R,D,V,S,E,F,m,r,u,v) ∧ GhMovingSplit(U,R,D,V,S,E,F,m,l,b,c)) ∨
       (GhMovingSplit(V,S,E,U,R,D,F,m,r,v,u) ∧ GhMovingSplit(V,S,E,U,R,D,F,m,l,c,b)))))⟫

include left right in
theorem gh_moving_split_iff (rm : M.mem r m) (ud : M.mem u D) (ve : M.mem v E)
    (uu : Rd_entry_d u u' f) (vv : Rd_entry_d v v' t) :
    GhMovingSplit Z U R D V S E F m r u v ↔ GhMovingSplit Z U' R' D' V' S' E' F m r u' v' :=
  and_congr (left.rows r rm u ud u' uu).2 (not_congr (right.rows r rm v ve v' vv).2)

include left right in
set_option maxHeartbeats 3700000 in
theorem gh_moving_edge_image (edge : GhMovingEdge Z w U R D V S E F m r u v l b c)
    (uu : Rd_entry_d u u' f) (vv : Rd_entry_d v v' t)
    (bb : Rd_entry_d b b' f) (cc : Rd_entry_d c c' t) :
    GhMovingEdge Z w U' R' D' V' S' E' F m r u' v' l b' c' := by
  obtain ⟨rm,ud,ve,lm,lr,bd,ce,d,i,j,rd,step⟩ := edge
  have p := (gh_moving_split_iff Z left right rm ud ve uu vv).mp
  have n := (gh_moving_split_iff Z right left rm ve ud vv uu).mp
  have p' := (gh_moving_split_iff Z left right lm bd ce bb cc).mp
  have n' := (gh_moving_split_iff Z right left lm ce bd cc bb).mp
  refine ⟨rm,(left.rows r rm _ ud _ uu).1,(right.rows r rm _ ve _ vv).1,lm,lr,
    (left.rows l lm _ bd _ bb).1,(right.rows l lm _ ce _ cc).1,d,i,j,rd,?_⟩
  rcases step with ⟨op,ir,jr,sub,rfl,rfl,sign⟩ | ⟨op,iw,eq,⟨z,zu,up⟩,⟨y,yv,put⟩,sign⟩
  · exact .inl ⟨op,ir,jr,sub,left.single bb uu,right.single cc vv,
      sign.imp (fun h => ⟨p h.1,n' h.2⟩) (fun h => ⟨n h.1,p' h.2⟩)⟩
  obtain ⟨z',_,zu',up'⟩ := left.write uu iw zu up bb
  obtain ⟨y',_,yv',put'⟩ := right.write vv iw yv put cc
  exact .inr ⟨op,iw,eq,⟨z',zu',up'⟩,⟨y',yv',put'⟩,
    sign.imp (fun h => ⟨p h.1,p' h.2⟩) (fun h => ⟨n h.1,n' h.2⟩)⟩

include left right in
/-- Keep *named* writes in the output, even when both witnesses move. -/
theorem gh_moving_writes (edge : GhMovingEdge Z w U R D V S E F m r u v l b c)
    (uu : Rd_entry_d u u' f) (vv : Rd_entry_d v v' t)
    (iw : M.mem i w) (zu : M.mem z U) (yv : M.mem y V)
    (up : Senv_update_d J u i z b) (put : Senv_update_d J v i y c) :
    ∃ b' c' z' y', Rd_entry_d b b' f ∧ Rd_entry_d c c' t ∧
      Rd_entry_d z z' f ∧ Rd_entry_d y y' t ∧ M.mem z' U' ∧ M.mem y' V' ∧
      Senv_update_d J u' i z' b' ∧ Senv_update_d J v' i y' c' ∧ M.mem l r ∧
      GhMovingEdge Z w U' R' D' V' S' E' F m r u' v' l b' c' := by
  obtain ⟨b',bb⟩ := left.total b edge.2.2.2.2.2.1
  obtain ⟨c',cc⟩ := right.total c edge.2.2.2.2.2.2.1
  obtain ⟨z',zz,zu',up'⟩ := left.write uu iw zu up bb
  obtain ⟨y',yy,yv',put'⟩ := right.write vv iw yv put cc
  exact ⟨b',c',z',y',bb,cc,zz,yy,zu',yv',up',put',edge.2.2.2.2.1,
    gh_moving_edge_image Z left right edge uu vv bb cc⟩

#print axioms gh_moving_split_iff
#print axioms gh_moving_edge_image
#print axioms gh_moving_writes
end UltimateL.Intro.RankMarker
