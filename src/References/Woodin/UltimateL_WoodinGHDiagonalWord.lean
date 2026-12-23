import UltimateL_WoodinGHVoteChartedBoundary
import UltimateL_WoodinHCChartMatrixTree

/-! Row zero describes a candidate branch. Row n+1 checks the
column selected by its prefix of length n. The two finite prefixes
in a test have independent lengths. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded
variable {w R E X Y D U A B C L P Q G H T W N F S f g a b c n i j r x y z η θ : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
open Pmax InnerModel.Relative

variable {t q r k v s u m l i o : M.Domain}
set_predicate GhTapeSync / ghTapeSync_m (f g q) in M :=
  ⟪∀ r k u a b c, GhChartTapeRead(f,g,q,r,k,u) → kpair0_sat_l(u,a,b) →
    GhChartTapeInput(q,k,c) → GhEqual(a,c)⟫

set_predicate GhRowPrefix / ghRowPrefix_m (Q f g q r n s) in M using J, Z.1 :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(s,n,Q) ∧ ∀ k v,
    rd_entry0_sat_l(k,v,s) → GhChartTapeRead(f,g,q,r,k,v)⟫

set_predicate GhDiagonalWord / ghDiagonalWord_m (w Q L f g o q) in M using Z, J, Z.1 :=
  ⟪GhTapeSync(f,g,q) ∧
    ∀ n ∈ w, ∀ r ∈ w, Formula.satisfies_isSuccessor_iff(r,n) →
      ∀ s, GhRowPrefix(Q,f,g,q,o,n,s) →
        ∀ m ∈ w, ∀ t, GhRowPrefix(Q,f,g,q,r,m,t) →
          ∃ T, rd_entry0_sat_l(s,T,L) ∧ t ∈ T⟫

theorem gh_tape_extend (sub : M.MemberSubset t q) (h : GhChartTapeRead (M := M) f g t r k v) :
    GhChartTapeRead (M := M) f g q r k v := by
  obtain ⟨i,u,a,⟨x,p,xt⟩,ir,ik,uv⟩ := h
  exact ⟨i,u,a,⟨x,p,sub x xt⟩,ir,ik,uv⟩

theorem gh_row_prefix_extend (sub : M.MemberSubset t q) (h : GhRowPrefix Z Q f g t r n s) :
    GhRowPrefix Z Q f g q r n s := ⟨h.1,fun k v kv => gh_tape_extend sub (h.2 k v kv)⟩

theorem gh_diagonal_word_cut (sub : M.MemberSubset t q) (h : GhDiagonalWord Z w Q L f g o q) :
    GhDiagonalWord Z w Q L f g o t := by
  constructor
  · rintro r k u a b c rd pair ⟨v,x,⟨i,p,it⟩,vx⟩
    exact h.1 r k u a b c (gh_tape_extend sub rd) pair ⟨v,x,⟨i,p,sub i it⟩,vx⟩
  intro n nw r rw succ s first m mw v later
  exact h.2 n nw r rw succ s (gh_row_prefix_extend Z sub first) m mw v
    (gh_row_prefix_extend Z sub later)

theorem gh_diagonal_tree (w Q L f g o H : M.Domain) :
    ∃ S, Tree_d (M := M) H S ∧
      ∀ q, M.mem q S ↔ M.mem q H ∧ GhDiagonalWord Z w Q L f g o q := by
  obtainₛ S,read := ⟪q ∈ H | GhDiagonalWord(w,Q,L,f,g,o,q)⟫ using J
  exact ⟨S,⟨fun q qs => ((read q).mp qs).1,fun q qs t th sub =>
    (read t).mpr ⟨th,gh_diagonal_word_cut Z sub ((read q).mp qs).2⟩⟩,read⟩

#print axioms gh_tape_extend
#print axioms gh_row_prefix_extend
#print axioms gh_diagonal_word_cut
#print axioms gh_diagonal_tree
end UltimateL.Intro.RankMarker
