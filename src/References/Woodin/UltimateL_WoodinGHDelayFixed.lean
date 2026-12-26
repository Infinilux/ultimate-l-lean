import UltimateL_SteelContinuous
import YesMetaZFC.SetTheory.DependentChoice

/-! The native simultaneous-response fixed point. A genuine set-coded
operator on the space of internal real charts admits a fixed chart
when it raises agreement by one coordinate. This uses unique iteration
and diagonalization in ZF, not an external sequence or choice. -/
namespace UltimateL.Intro.Category
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Descriptive Internal
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate GhChartAgree / ghChartAgree_m (w R p F G) in M :=
  ⟪∀ i ∈ w, ∀ x ∈ R, ∀ y ∈ R, rd_entry0_sat_l(i,x,F) → rd_entry0_sat_l(i,y,G) → Initial(p,x,y)⟫

set_predicate GhDiagonal / ghDiagonal_m (w R X Q i k a) in M using Z.1 :=
  ⟪∃ j ∈ w, Formula.satisfies_isSuccessor_iff(j,k) ∧ ∃ F ∈ X, rd_entry0_sat_l(j,F,Q) ∧
    ∃ x ∈ R, rd_entry0_sat_l(i,x,F) ∧ rd_entry0_sat_l(k,a,x)⟫

set_predicate GhDiagonalRow / ghDiagonalRow_m (w R X Q i x) in M using Z.1 :=
  ⟪∀ k ∈ w, ∀ a ∈ w, rd_entry0_sat_l(k,a,x) ↔ GhDiagonal(w,R,X,Q,i,k,a)⟫

set_option maxHeartbeats 1000000 in
theorem gh_strict_delay_fixed_chart {w R X F A : M.Domain}
    (real : Baire_d I w R) (charts : M.IsFunctionSpace I X w R) (start : M.mem A X)
    (op : M.IsSetFunctionFromTo I F X X)
    (delay : ∀ p q H H' J J', M.mem p w → M.SuccessorOf q p →
      Rd_entry_d (M := M) H J F → Rd_entry_d (M := M) H' J' F →
      GhChartAgree (M := M) w R p H H' → GhChartAgree (M := M) w R q J J') :
    ∃ L, M.mem L X ∧ Rd_entry_d (M := M) L L F := by
  obtain ⟨Q,qf,_,run⟩ := ZFC.iterate_l I Z real.1 op start
  let wOrd := real.1.isOrdinal K
  have succ_le {k p q : M.Domain} (kp : M.mem k p) (pW : M.mem p w)
      (qW : M.mem q w) (qk : M.SuccessorOf q k) : q = p ∨ M.mem q p := by
    rcases KP.ordinal_trichotomy_l K (wOrd.mem qW) (wOrd.mem pW) with h|h|h
    · exact .inl h
    · exact .inr h
    · rcases (qk p).mp h with h|h
      · exact (KP.mem_irrefl_d K p ((wOrd.mem pW).transitive k kp p h)).elim
      · have eq : p = k := Z.1.eq_of_same_members p k h
        exact (KP.mem_irrefl_d K p (eq.symm ▸ kp)).elim
  have all : ∀ p, M.mem p w → ∀ i, M.mem i w → ∀ j, M.mem j w →
      (p = i ∨ M.mem p i) → (p = j ∨ M.mem p j) →
      ∀ H, M.mem H X → ∀ J, M.mem J X → Rd_entry_d (M := M) i H Q → Rd_entry_d (M := M) j J Q →
      GhChartAgree (M := M) w R p H J := by
    apply real.1.induction (fun p => ∀ i, M.mem i w → ∀ j, M.mem j w →
      (p = i ∨ M.mem p i) → (p = j ∨ M.mem p j) →
      ∀ H, M.mem H X → ∀ J, M.mem J X → Rd_entry_d (M := M) i H Q → Rd_entry_d (M := M) j J Q →
      GhChartAgree (M := M) w R p H J)
    · obtainₛ C,read := ⟪p ∈ w | ∀ i ∈ w, ∀ j ∈ w,
        (p = i ∨ p ∈ i) → (p = j ∨ p ∈ j) → ∀ H ∈ X, ∀ J ∈ X,
        rd_entry0_sat_l(i,H,Q) → rd_entry0_sat_l(j,J,Q) → GhChartAgree(w,R,p,H,J)⟫
      exact ⟨C,read⟩
    · intro z empty _ _ _ _ _ _ _ _ _ _ _ _ i _ x _ y _ _ _ k kz
      exact (empty k kz).elim
    · intro p pw ih q qp i iw j jw qi qj H _ J _ iH jJ
      have pred (b) (bw : M.mem b w) (qb : q = b ∨ M.mem q b) :
          ∃ c, M.mem c w ∧ M.SuccessorOf b c ∧ (p = c ∨ M.mem p c) := by
        rcases qb with rfl|qb
        · exact ⟨p,pw,qp,.inl rfl⟩
        obtain ⟨c,cw,bc⟩ := real.1.exists_predecessor_of_mem_of_nonempty Z bw ⟨q,qb⟩
        refine ⟨c,cw,bc,.inr ?_⟩
        rcases (bc q).mp qb with h|h
        · exact (wOrd.mem cw).transitive q h p qp.predecessor_mem
        · exact (Z.1.eq_of_same_members q c h) ▸ qp.predecessor_mem
      obtain ⟨i',i'w,ii',pi⟩ := pred i iw qi
      obtain ⟨j',j'w,jj',pj⟩ := pred j jw qj
      obtain ⟨H',hX,iH'⟩ := qf.2.2 i' i'w
      obtain ⟨J',jX,jJ'⟩ := qf.2.2 j' j'w
      exact delay p q H' J' H J pw qp (run i' i H' H ii' iH' iH)
        (run j' j J' J jj' jJ' jJ) (ih i' i'w j' j'w pi pj H' hX J' jX iH' jJ')
  obtainₛ L,lf,read := ⟪i ∈ w ↦ x ∈ R | x ∈ R ∧ GhDiagonalRow(w,R,X,Q,i,x)⟫ using I
  case total =>
    intro i iw
    obtainₛ x,xf,law := ⟪k ∈ w ↦ a ∈ w | a ∈ w ∧ GhDiagonal(w,R,X,Q,i,k,a)⟫ using I
    case total =>
      intro k kw
      obtain ⟨j,jk,jw⟩ := real.1.1.2 k kw
      obtain ⟨B,bX,jB⟩ := qf.2.2 j jw
      obtain ⟨r,rR,ir⟩ := ((charts B).mp bX).2.2 i iw
      obtain ⟨a,aw,ka⟩ := ((real.2 r).mp rR).2.2 k kw
      exact ⟨a,aw,j,jw,jk,B,bX,jB,r,rR,ir,ka⟩
    case unique =>
      rintro k _ a b ⟨_,j,_,jk,B,bX,jB,r,rR,ir,ka⟩ ⟨_,l,_,lk,C,_,lC,s,_,is,kb⟩
      obtain rfl := jk.eq Z.1 lk
      obtain rfl := qf.1.2 _ _ _ jB lC
      obtain rfl := ((charts B).mp bX).1.2 _ _ _ ir is
      exact ((real.2 r).mp rR).1.2 _ _ _ ka kb
    exact ⟨x,(real.2 x).mpr xf,fun k kw a aw => (law k a).trans
      ((and_iff_right kw).trans (and_iff_right aw))⟩
  case unique =>
    rintro i _ x y ⟨xr,s⟩ ⟨yr,t⟩
    refine Fn0_d.ext_l Z.1 (fn0_of_function_l K ((real.2 x).mp xr))
      (fn0_of_function_l K ((real.2 y).mp yr)) ?_
    intro k kw
    obtain ⟨a,aw,ka⟩ := ((real.2 x).mp xr).2.2 k kw
    exact ⟨a,ka,(t k kw a aw).mpr ((s k kw a aw).mp ka)⟩
  have Lx := (charts L).mpr lf
  have agree p (pw : M.mem p w) H (hX : M.mem H X) (pH : Rd_entry_d (M := M) p H Q) :
      GhChartAgree (M := M) w R p H L := by
    intro i iw x xr y yr ix iy k kp a ka
    have kw := wOrd.transitive p pw k kp
    obtain ⟨j,jk,jw⟩ := real.1.1.2 k kw
    obtain ⟨B,bX,jB⟩ := qf.2.2 j jw
    obtain ⟨r,rR,ir⟩ := ((charts B).mp bX).2.2 i iw
    have ar := all j jw p pw j jw (succ_le kp pw jw jk) (.inl rfl)
      H hX B bX pH jB i iw x xr r rR ix ir k jk.predecessor_mem a ka
    exact (((read i y).mp iy).2.2 k kw a (((real.2 x).mp xr).output_mem_of_pairMember ka)).mpr
      ⟨j,jw,jk,B,bX,jB,r,rR,ir,ar⟩
  obtain ⟨L',lX,ll⟩ := op.2.2 L Lx
  have eq : L' = L := by
    apply ((charts L').mp lX).1.1.eq_of_pairMember_iff Z.1 lf.1.1
    intro i x
    have matchRow x y (iy : Rd_entry_d (M := M) i y L) (ix : Rd_entry_d (M := M) i x L') : x = y := by
      have xR := ((charts L').mp lX).output_mem_of_pairMember ix
      have yR := lf.output_mem_of_pairMember iy
      have iw := lf.input_mem_of_pairMember iy
      refine Fn0_d.ext_l Z.1 (fn0_of_function_l K ((real.2 x).mp xR))
        (fn0_of_function_l K ((real.2 y).mp yR)) ?_
      intro k kw
      obtain ⟨j,jk,jw⟩ := real.1.1.2 k kw
      obtain ⟨B,bX,kB⟩ := qf.2.2 k kw
      obtain ⟨C,cX,jC⟩ := qf.2.2 j jw
      obtain ⟨r,rR,ir⟩ := ((charts C).mp cX).2.2 i iw
      obtain ⟨a,aw,ra⟩ := ((real.2 r).mp rR).2.2 k kw
      have xa := delay k j B L C L' kw jk (run k j B C jk kB jC) ll (agree k kw B bX kB)
        i iw r rR x xR ir ix k jk.predecessor_mem a ra
      have ya := agree j jw C cX jC i iw r rR y yR ir iy k jk.predecessor_mem a ra
      exact ⟨a,xa,ya⟩
    constructor
    · intro ix
      obtain ⟨y,_,iy⟩ := lf.2.2 i (((charts L').mp lX).input_mem_of_pairMember ix)
      exact (matchRow x y iy ix).symm ▸ iy
    · intro ix
      obtain ⟨y,_,iy⟩ := ((charts L').mp lX).2.2 i (lf.input_mem_of_pairMember ix)
      obtain rfl := matchRow y x ix iy
      exact iy
  exact ⟨L,Lx,eq ▸ ll⟩

#print axioms gh_strict_delay_fixed_chart
end UltimateL.Intro.Category
