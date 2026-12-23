import UltimateL_WoodinGHHoldPivotOtherCoordinate

/-! A truth-guided two-assignment descent inside the actual upper evaluator.
On existential moves the accepting side supplies a successful value; the
rejecting side may use any response allowed by the two given relations on
values and updated environments. NOR swaps the truth signs. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w W S P F m k a₀ b₀ r a b l c d Q A H : M.Domain}

set_predicate GhPivotDisagrees / ghPivotDisagrees_m (W S P F m r a b) in M using J :=
  ⟪¬(Ssat_d(W,S,P,F,m,r,a) ↔ Ssat_d(W,S,P,F,m,r,b))⟫

set_predicate GhPivotGameMark / ghPivotGameMark_m (r a b G) in M using Z.1 :=
  ⟪∃ p, kpair0_sat_l(p,a,b) ∧ rd_entry0_sat_l(r,p,G)⟫

set_option maxHeartbeats 4800000 in
set_predicate GhPivotGameEdge / ghPivotGameEdge_m (w W S P F m Q A r a b l c d) in M using J, Z, Z.1 :=
  ⟪r ∈ m ∧ a ∈ P ∧ b ∈ P ∧ l ∈ m ∧ l ∈ r ∧ c ∈ P ∧ d ∈ P ∧
    GhPivotDisagrees(W,S,P,F,m,r,a,b) ∧ GhPivotDisagrees(W,S,P,F,m,l,c,d) ∧
    ∃ inst i j, rd_entry0_sat_l(r,inst,F) ∧
     ((gh_nor_edge_read(inst,i,j) ∧ (GhEqual(l,i) ∨ GhEqual(l,j)) ∧ GhEqual(a,c) ∧ GhEqual(b,d)) ∨
      (gh_ex_edge_read(inst,i,j) ∧ GhEqual(l,j) ∧ ∃ x ∈ W, ∃ y ∈ W,
        rd_entry0_sat_l(x,y,Q) ∧ Senv_update_d(a,i,x,c) ∧ Senv_update_d(b,i,y,d) ∧
        rd_entry0_sat_l(c,d,A)))⟫

set_option maxHeartbeats 5000000 in
set_predicate GhPivotGameReach / ghPivotGameReach_m (w W S P F m Q A k a₀ b₀ r a b) in M using J, Z, Z.1 :=
  ⟪r ∈ m ∧ (r ∈ k ∨ GhEqual(r,k)) ∧ a ∈ P ∧ b ∈ P ∧ rd_entry0_sat_l(a,b,A) ∧ GhPivotDisagrees(W,S,P,F,m,r,a,b) ∧
    ∀ G, GhPivotGameMark(k,a₀,b₀,G) →
      (∀ i a b j c d, GhPivotGameMark(i,a,b,G) →
        GhPivotGameEdge(w,W,S,P,F,m,Q,A,i,a,b,j,c,d) → GhPivotGameMark(j,c,d,G)) →
      GhPivotGameMark(r,a,b,G)⟫

theorem gh_pivot_game_start (km : M.mem k m) (ap : M.mem a₀ P) (bp : M.mem b₀ P)
    (split : GhPivotDisagrees Z W S P F m k a₀ b₀) (init : Rd_entry_d a₀ b₀ A) :
    GhPivotGameReach Z w W S P F m Q A k a₀ b₀ k a₀ b₀ :=
  ⟨km,.inr rfl,ap,bp,init,split,fun _ seed _ => seed⟩

theorem gh_pivot_game_follow (pr : Sfm_d J w m F) (km : M.mem k m)
    (reach : GhPivotGameReach Z w W S P F m Q A k a₀ b₀ r a b)
    (edge : GhPivotGameEdge Z w W S P F m Q A r a b l c d) :
    GhPivotGameReach Z w W S P F m Q A k a₀ b₀ l c d := by
  obtain ⟨_,rk,_,_,before,_,path⟩ := reach
  have saved := edge
  obtain ⟨_,_,_,lm,lr,cp,dp,_,split,_,_,_,_,move⟩ := edge
  have after : Rd_entry_d c d A := by
    rcases move with ⟨_,_,rfl,rfl⟩|⟨_,_,x,_,y,_,_,_,_,matched⟩
    · exact before
    exact matched
  exact ⟨lm,.inl (rk.elim (fun h => (pr.2.1.1.mem km).transitive r h l lr) (fun eq => eq ▸ lr)),
    cp,dp,after,split,fun G start close => close r a b l c d (path G start close) saved⟩

/-- A genuine quantified obstruction. Every successful value on the accepting
side has no permitted reply from the other side's actual quantifier domain.
The responding quantifier can use every object in W, including objects not
already in either environment. -/
def GhPivotGameRefusal (W S P F m Q A r a b : M.Domain) : Prop :=
  ∃ inst i j, Rd_entry_d r inst F ∧ Sop_d J 3 inst i j ∧ M.mem j r ∧
    ((Ssat_d J W S P F m r a ∧ ¬ Ssat_d J W S P F m r b ∧
      (∃ x c, M.mem x W ∧ Senv_update_d J a i x c ∧ Ssat_d J W S P F m j c) ∧
      ∀ x c, M.mem x W → Senv_update_d J a i x c → Ssat_d J W S P F m j c →
        ∀ y d, M.mem y W → Senv_update_d J b i y d → ¬(Rd_entry_d x y Q ∧ Rd_entry_d c d A)) ∨
     (Ssat_d J W S P F m r b ∧ ¬ Ssat_d J W S P F m r a ∧
      (∃ y d, M.mem y W ∧ Senv_update_d J b i y d ∧ Ssat_d J W S P F m j d) ∧
      ∀ y d, M.mem y W → Senv_update_d J b i y d → Ssat_d J W S P F m j d →
        ∀ x c, M.mem x W → Senv_update_d J a i x c → ¬(Rd_entry_d x y Q ∧ Rd_entry_d c d A)))

set_option maxHeartbeats 5200000 in
theorem gh_pivot_game_terminal (pr : Sfm_d J w m F) (ev : Seval_d J W S P F m H)
    (stable : GhStableSpace Z w W P) (rm : M.mem r m) (ap : M.mem a P) (bp : M.mem b P)
    (split : GhPivotDisagrees Z W S P F m r a b)
    (stop : ∀ l c d, ¬GhPivotGameEdge Z w W S P F m Q A r a b l c d) :
    (∃ inst i j, Rd_entry_d r inst F ∧ (Sop_d J 0 inst i j ∨ Sop_d J 1 inst i j)) ∨
    GhPivotGameRefusal Z W S P F m Q A r a b := by
  classical
  obtain ⟨inst,rd⟩ := (pr.2.1.2.2 r).mp rm
  have sub l (lr : M.mem l r) := pr.2.1.1.transitive r rm l lr
  rcases pr.2.2 r inst rd with ⟨i,j,op,_,_⟩|⟨i,j,op,_,_⟩|⟨i,j,op,ir,jr⟩|⟨i,j,op,iw,jr⟩
  · exact .inl ⟨inst,i,j,rd,.inl op⟩
  · exact .inl ⟨inst,i,j,rd,.inr op⟩
  · exfalso
    apply split
    have eq l (lr : M.mem l r) (child : l = i ∨ l = j) :
        Ssat_d J W S P F m l a ↔ Ssat_d J W S P F m l b := by
      apply Classical.byContradiction
      intro diff
      exact stop l a b ⟨rm,ap,bp,sub l lr,lr,ap,bp,split,diff,inst,i,j,rd,
        .inl ⟨op,child,rfl,rfl⟩⟩
    exact (ssat_nor_l J Z pr ev rd op ap).trans
      ((not_congr (or_congr (eq i ir (.inl rfl)) (eq j jr (.inr rfl)))).trans
        (ssat_nor_l J Z pr ev rd op bp).symm)
  right
  have left := ssat_exists_l J Z pr ev rd op ap
  have right := ssat_exists_l J Z pr ev rd op bp
  refine ⟨inst,i,j,rd,op,jr,?_⟩
  by_cases la : Ssat_d J W S P F m r a
  · have nb : ¬ Ssat_d J W S P F m r b := fun yes => split (iff_of_true la yes)
    refine .inl ⟨la,nb,left.mp la,?_⟩
    intro x c xw upc yes y d yw upd permit
    have no : ¬Ssat_d J W S P F m j d := fun ok => nb (right.mpr ⟨y,d,yw,upd,ok⟩)
    exact stop j c d ⟨rm,ap,bp,sub j jr,jr,(stable a ap).2 i iw x xw c upc,
      (stable b bp).2 i iw y yw d upd,split,fun eq => no (eq.mp yes),inst,i,j,rd,
      .inr ⟨op,rfl,x,xw,y,yw,permit.1,upc,upd,permit.2⟩⟩
  have rb : Ssat_d J W S P F m r b := Classical.byContradiction fun no =>
    split (iff_of_false la no)
  refine .inr ⟨rb,la,right.mp rb,?_⟩
  intro y d yw upd yes x c xw upc permit
  have no : ¬Ssat_d J W S P F m j c := fun ok => la (left.mpr ⟨x,c,xw,upc,ok⟩)
  exact stop j c d ⟨rm,ap,bp,sub j jr,jr,(stable a ap).2 i iw x xw c upc,
    (stable b bp).2 i iw y yw d upd,split,fun eq => no (eq.mpr yes),inst,i,j,rd,
    .inr ⟨op,rfl,x,xw,y,yw,permit.1,upc,upd,permit.2⟩⟩

set_option maxHeartbeats 6000000 in
theorem gh_pivot_game_descent (pr : Sfm_d J w m F) (ev : Seval_d J W S P F m H)
    (stable : GhStableSpace Z w W P) (km : M.mem k m) (ap : M.mem a₀ P) (bp : M.mem b₀ P)
    (split : GhPivotDisagrees Z W S P F m k a₀ b₀) (Q A : M.Domain) (init : Rd_entry_d a₀ b₀ A) :
    ∃ r a b, GhPivotGameReach Z w W S P F m Q A k a₀ b₀ r a b ∧
      ((∃ inst i j, Rd_entry_d r inst F ∧ (Sop_d J 0 inst i j ∨ Sop_d J 1 inst i j)) ∨
       GhPivotGameRefusal Z W S P F m Q A r a b) := by
  obtainₛ X,read := ⟪r ∈ m | ∃ a b, GhPivotGameReach(w,W,S,P,F,m,Q,A,k,a₀,b₀,r,a,b)⟫ using J
  obtain ⟨r,rx,minimal⟩ := KP.mem_minimal_exists_d K
    ⟨k,(read k).mpr ⟨km,a₀,b₀,gh_pivot_game_start Z km ap bp split init⟩⟩
  obtain ⟨rm,a,b,reach⟩ := (read r).mp rx
  refine ⟨r,a,b,reach,gh_pivot_game_terminal Z pr ev stable rm reach.2.2.1
    reach.2.2.2.1 reach.2.2.2.2.2.1 ?_⟩
  intro l c d edge
  exact minimal l ((read l).mpr ⟨edge.2.2.2.1,c,d,gh_pivot_game_follow Z pr km reach edge⟩)
    edge.2.2.2.2.1

#print axioms gh_pivot_game_terminal
#print axioms gh_pivot_game_descent
end UltimateL.Intro.RankMarker
