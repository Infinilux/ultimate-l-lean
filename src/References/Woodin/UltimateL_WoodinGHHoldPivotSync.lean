import UltimateL_WoodinGHHoldPivotGame

/-! Synchronize quantifier replies on their actual common domain, storing
the original unequal values at every slot where the assignments still
differ. This takes the two live environments to a genuine disagreeing atom
on a truth-guided path, not just an atom earlier in the instruction order. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w W S P F m k a₀ b₀ r a b l c d Q A H : M.Domain}

set_option maxHeartbeats 3000000 in
set_predicate GhPivotRetains / ghPivotRetains_m (a₀ b₀ c d) in M using Z.1 :=
  ⟪∀ n x y, rd_entry0_sat_l(n,x,c) → rd_entry0_sat_l(n,y,d) → ¬GhEqual(x,y) →
    rd_entry0_sat_l(n,x,a₀) ∧ rd_entry0_sat_l(n,y,b₀)⟫

private theorem keep_update {i v : M.Domain} (kept : GhPivotRetains (M:=M) a₀ b₀ a b)
    (u : Senv_update_d J a i v c) (p : Senv_update_d J b i v d) :
    GhPivotRetains (M:=M) a₀ b₀ c d := by
  intro n x y nx ny ne
  rcases (u.2 n x).mp nx with ⟨ni,xv⟩|⟨ni,old⟩ <;>
    rcases (p.2 n y).mp ny with ⟨ni',yv⟩|⟨ni',old'⟩
  · exact (ne (xv.trans yv.symm)).elim
  · exact (ni' ni).elim
  · exact (ni ni').elim
  exact kept n x y old old' ne

private theorem atom_value (pr : Sfm_d J w m F) (ev : Seval_d J W S P F m H)
    (stable : GhStableSpace Z w W P) (ap : M.mem a P) (bp : M.mem b P)
    (split : GhPivotDisagrees Z W S P F m r a b)
    (atom : ∃ inst i j, Rd_entry_d r inst F ∧ (Sop_d J 0 inst i j ∨ Sop_d J 1 inst i j)) :
    ∃ n x y, M.mem n w ∧ GhPivotAtomicRead Z F r n ∧ Rd_entry_d n x a ∧ Rd_entry_d n y b ∧ x ≠ y := by
  classical
  obtain ⟨inst,i,j,rd,op⟩ := atom
  have fa := (stable a ap).1
  have fb := (stable b bp).1
  have ij : M.mem i w ∧ M.mem j w := by
    rcases op with h|h <;> exact (pr.2.2 r inst rd).refs_l J K h
  apply Classical.byContradiction
  intro none
  apply split
  have agree n (nw : M.mem n w) (tst : GhPivotAtomicRead Z F r n) (z : M.Domain) :
      Rd_entry_d n z a ↔ Rd_entry_d n z b := by
    obtain ⟨x,_,nx⟩ := fa.2.2 n nw
    obtain ⟨y,_,ny⟩ := fb.2.2 n nw
    have eq := Classical.byContradiction (p:=x=y) fun ne => none ⟨n,x,y,nw,tst,nx,ny,ne⟩
    subst y
    exact ⟨fun h => (fa.1.2 n x z nx h) ▸ ny,fun h => (fb.1.2 n x z ny h) ▸ nx⟩
  have ii : GhPivotAtomicRead Z F r i := ⟨inst,j,rd,.inl op⟩
  have jj : GhPivotAtomicRead Z F r j := ⟨inst,i,rd,.inr op⟩
  rcases op with rel|eq
  · rw [ssat_op_l J Z pr ev rd 0 rel a,ssat_op_l J Z pr ev rd 0 rel b,
      and_iff_right ap,and_iff_right bp]
    exact exists_congr fun x => exists_congr fun y =>
      and_congr (agree i ij.1 ii x) (and_congr (agree j ij.2 jj y) Iff.rfl)
  rw [ssat_op_l J Z pr ev rd 1 eq a,ssat_op_l J Z pr ev rd 1 eq b,
    and_iff_right ap,and_iff_right bp]
  exact exists_congr fun x => and_congr (agree i ij.1 ii x) (agree j ij.2 jj x)

set_option maxHeartbeats 6500000 in
theorem gh_pivot_sync_atomic (pr : Sfm_d J w m F) (ev : Seval_d J W S P F m H)
    (stable : GhStableSpace Z w W P) (km : M.mem k m) (ap : M.mem a₀ P) (bp : M.mem b₀ P)
    (split : GhPivotDisagrees Z W S P F m k a₀ b₀) :
    ∃ Q A r a b n x y,
      (∀ s t, Rd_entry_d s t Q ↔ M.mem s W ∧ M.mem t W ∧ s = t) ∧
      (∀ s t, Rd_entry_d s t A ↔ M.mem s P ∧ M.mem t P ∧ GhPivotRetains (M:=M) a₀ b₀ s t) ∧
      GhPivotGameReach Z w W S P F m Q A k a₀ b₀ r a b ∧ GhPivotAtomicRead Z F r n ∧
      M.mem n w ∧ Rd_entry_d n x a ∧ Rd_entry_d n y b ∧ x ≠ y ∧
      Rd_entry_d n x a₀ ∧ Rd_entry_d n y b₀ := by
  obtainₛ Q,_q,diag := ⟪s,t ∈ W | GhEqual(s,t)⟫ using J
  obtainₛ A,_a,corr := ⟪s,t ∈ P | GhPivotRetains(a₀,b₀,s,t)⟫ using J
  have init := (corr a₀ b₀).mpr ⟨ap,bp,fun _ _ _ h p _ => ⟨h,p⟩⟩
  obtain ⟨r,a,b,reach,term⟩ := gh_pivot_game_descent Z pr ev stable km ap bp split Q A init
  have keepReach := reach
  obtain ⟨rm,_,rp,sp,allow,diff,_⟩ := reach
  have before := ((corr a b).mp allow).2.2
  rcases term with hit|refuse
  · obtain ⟨n,x,y,nw,read,nx,ny,ne⟩ := atom_value Z pr ev stable rp sp diff hit
    exact ⟨Q,A,r,a,b,n,x,y,diag,corr,keepReach,read,nw,nx,ny,ne,before n x y nx ny ne⟩
  obtain ⟨inst,i,j,rd,op,jr,refuse⟩ := refuse
  have iw : M.mem i w := ((pr.2.2 r inst rd).refs_l J K op).1
  exfalso
  rcases refuse with ⟨_,_,⟨x,c,xw,uc,yes⟩,no⟩|⟨_,_,⟨y,d,yw,ud,yes⟩,no⟩
  · obtain ⟨d,ud,_⟩ := senv_update_exists_l J Z (stable b sp).1 iw xw
    exact no x c xw uc yes x d xw ud
      ⟨(diag x x).mpr ⟨xw,xw,rfl⟩,(corr c d).mpr
        ⟨(stable a rp).2 i iw x xw c uc,(stable b sp).2 i iw x xw d ud,
         keep_update Z before uc ud⟩⟩
  obtain ⟨c,uc,_⟩ := senv_update_exists_l J Z (stable a rp).1 iw yw
  exact no y d yw ud yes y c yw uc
    ⟨(diag y y).mpr ⟨yw,yw,rfl⟩,(corr c d).mpr
      ⟨(stable a rp).2 i iw y yw c uc,(stable b sp).2 i iw y yw d ud,
       keep_update Z before uc ud⟩⟩

#print axioms gh_pivot_sync_atomic
end UltimateL.Intro.RankMarker
