import UltimateL_WoodinGHDiagonalRows

/-! Pack all rows into one branch. In row n+1 the tree is selected
by the actual prefix read from row zero, including the ordinal labels. -/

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
variable (hw : M.IsOmega w) (idx : Kc_index_d J w f g)
    (pair : M.IsCartesianProduct J Q w η) (prod : M.IsCartesianProduct J A w Q)
    (fs : Fseq_space_d J w Q F) (hs : Fseq_space_d J w A H)
    (read : ∀ t, M.mem t S ↔ M.mem t H ∧ GhDiagonalWord Z w Q L f g o t)
    (qf : M.IsSetFunctionFromTo J q w A) (qb : Branch_d (M := M) H S q)

include hw dc idx prod fs read in
set_option maxHeartbeats 1800000 in
theorem gh_diagonal_complete (zero : ∀ i, ¬ M.mem i o) (ow : M.mem o w)
    (path : GhDiagonalPath Z w Q F L x) : Tp_projection_d J w w A H S x := by
  obtain ⟨b,bf,left,good⟩ := path
  obtain ⟨W,B,ws,arr,row⟩ := gh_diagonal_rows Z dc hw fs zero bf left good
  obtain ⟨t,tf,tr⟩ := gh_chart_row_branch_tape Z idx ws arr
  have xf := fn0_of_function_l K left.1
  obtain ⟨q,fq,zip⟩ := td_zip_exists_l Z prod xf (fn0_of_function_l K tf)
  have same {r k v p} (rp : Rd_entry_d r p B) (h : GhChartTapeRead f g q r k v) :
      Rd_entry_d k v p := by
    obtain ⟨n,l,a,nl,nr,nk,lm⟩ := h
    obtain ⟨_,v',_,nv,lm'⟩ := (zip n l).mp nl
    obtain rfl := (kpair_injective_l M lm' lm).2
    obtain ⟨_,r',k',p',nr',nk',rp',kv⟩ := (tr n v').mp nv
    obtain rfl := (fn0_function_l K idx.fst).1.2 n r r' nr nr'
    obtain rfl := (fn0_function_l K idx.snd).1.2 n k k' nk nk'
    obtain rfl := arr.1.2 r p p' rp rp'
    exact kv
  have cut {r p n s} (rp : Rd_entry_d r p B) (pr : GhRowPrefix Z Q f g q r n s) :
      M.MemberSubset s p := by
    intro u us
    obtain ⟨k,v,uv⟩ := pr.1.1.1 u us
    obtain ⟨u',pair,up⟩ := same rp (pr.2 k v ⟨u,uv,us⟩)
    exact kpair_unique_l M Z.1 pair uv ▸ up
  have ok : GhDiagonalWord Z w Q L f g o q := by
    constructor
    · rintro r k u a β c ru ua ⟨v,d,kv,vc⟩
      have rw : M.mem r w := by
        obtain ⟨_,_,_,_,nr,_⟩ := ru
        exact (idx.fst.bound_l nr).2
      obtain ⟨p,_,rp⟩ := arr.2.2 r rw
      have ka := ((row r p rp).1.2 k a).mpr ⟨u,β,same rp ru,ua⟩
      obtain ⟨e,_,ke,_,ve⟩ := (zip k v).mp kv
      exact (left.1.1.2 k a e ka ke).trans (kpair_injective_l M ve vc).1
    intro n nw r rw succ s first m mw h later
    obtain ⟨p,_,op⟩ := arr.2.2 o ow
    obtain rfl := (row o p op).2.1 rfl
    obtain ⟨v,_,rv⟩ := arr.2.2 r rw
    obtain ⟨T,st,branch⟩ := (row r v rv).2.2 n nw succ s first.1 (cut op first)
    exact ⟨T,st,branch h ((fs h).mpr ⟨m,mw,later.1⟩) (cut rv later)⟩
  have qb : Branch_d (M := M) H S q :=
    fun r rh rq => (read r).mpr ⟨rh,gh_diagonal_word_cut Z rq ok⟩
  exact (tp_zip_branch_l Z prod xf).mpr ⟨t,q,fn0_of_function_l K tf,fq,zip,qb⟩

include hw dc idx pair prod fs hs in
theorem gh_diagonal_projection (zero : ∀ i, ¬ M.mem i o) (ow : M.mem o w)
    (fn : M.IsSetFunction J L) :
    ∃ S, Tree_d (M := M) H S ∧ ∀ x,
      Tp_projection_d J w w A H S x ↔ GhDiagonalPath Z w Q F L x := by
  obtain ⟨S,tree,read⟩ := gh_diagonal_tree Z w Q L f g o H
  exact ⟨S,tree,fun _ => ⟨gh_diagonal_sound Z hw idx pair prod fs hs read ow fn,
    gh_diagonal_complete Z dc hw idx prod fs read zero ow⟩⟩

#print axioms gh_diagonal_complete
#print axioms gh_diagonal_projection
end UltimateL.Intro.RankMarker
