import YesMetaZFC.Model.SetTheory.Internal.Support
import YesMetaZFC.SetTheory.InnerModel.Rudimentary.Construction
import YesMetaZFC.Tactic.DSL.SetTheory.Predicate

/-! Localize the support for one instruction of an internal program to actual
atomic operands in the initial segment, without assuming every ambient
assignment belongs to the model's relative assignment space. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {w B C N T Y q x α V E U D W P r u v b e : M.Domain}

/-- A coordinate actually read by membership or equality. -/
def GhPivotAtomicRead (F row n : M.Domain) : Prop :=
  ∃ d t, Rd_entry_d row d F ∧
    ((Sop_d J 0 d n t ∨ Sop_d J 1 d n t) ∨
     (Sop_d J 0 d t n ∨ Sop_d J 1 d t n))

/- Agreement at atomic operands below the given cut suffices for truth,
even on *relative* assignment spaces, provided both copies are stable under
single-witness updates. The induction uses a separated internal bad set. -/
set_option maxHeartbeats 4400000 in
theorem gh_pivot_atomic_support {m F W S P H s j A b c : M.Domain}
    (pr : Sfm_d J w m F) (ev : Seval_d J W S P F m H)
    (stable : ∀ a, M.mem a P → M.IsSetFunctionFromTo J a w W ∧
      ∀ i, M.mem i w → ∀ v, M.mem v W → ∀ b, Senv_update_d J a i v b → M.mem b P)
    (ts : M.TransitiveSet s) (jm : M.mem j m) (js : M.mem j s)
    (allReads : ∀ r n, M.mem r s → GhPivotAtomicRead Z F r n → M.mem n A)
    (bp : M.mem b P) (cp : M.mem c P) (same : Senv_agree_d J A b c) :
    Ssat_d J W S P F m j b ↔ Ssat_d J W S P F m j c := by
  classical
  obtainₛ Q,bad := ⟪r ∈ m | r ∈ s ∧ ¬∀ b ∈ P, ∀ c ∈ P, senv_agree_sat_l(A,b,c) →
    (ssat_sat_l(W,S,P,F,m,r,b) ↔ ssat_sat_l(W,S,P,F,m,r,c))⟫ using J
  apply Classical.byContradiction
  intro notSame
  obtain ⟨r,rq,minimal⟩ := KP.mem_minimal_exists_d K
    ⟨j,(bad j).mpr ⟨jm,js,fun ok => notSame (ok b bp c cp same)⟩⟩
  obtain ⟨rm,rs,fail⟩ := (bad r).mp rq
  have prev {l} (lr : M.mem l r) {a g} (ap : M.mem a P) (gp : M.mem g P)
      (agree : Senv_agree_d J A a g) : Ssat_d J W S P F m l a ↔ Ssat_d J W S P F m l g :=
    Classical.byContradiction fun no => minimal l ((bad l).mpr
      ⟨pr.2.1.1.transitive r rm l lr,ts r rs l lr,fun law => no (law a ap g gp agree)⟩) lr
  apply fail
  intro a ap g gp agree
  obtain ⟨d,rd⟩ := (pr.2.1.2.2 r).mp rm
  rcases pr.2.2 r d rd with ⟨i,l,op,_,_⟩|⟨i,l,op,_,_⟩|⟨i,l,op,ir,lr⟩|⟨i,l,op,iw,lr⟩
  · have ia := allReads r i rs ⟨d,l,rd,.inl (.inl op)⟩
    have la := allReads r l rs ⟨d,i,rd,.inr (.inl op)⟩
    rw [ssat_op_l J Z pr ev rd 0 op a,ssat_op_l J Z pr ev rd 0 op g,
      and_iff_right ap,and_iff_right gp]
    exact exists_congr fun x => exists_congr fun y =>
      and_congr (agree i x ia) (and_congr (agree l y la) Iff.rfl)
  · have ia := allReads r i rs ⟨d,l,rd,.inl (.inr op)⟩
    have la := allReads r l rs ⟨d,i,rd,.inr (.inr op)⟩
    rw [ssat_op_l J Z pr ev rd 1 op a,ssat_op_l J Z pr ev rd 1 op g,
      and_iff_right ap,and_iff_right gp]
    exact exists_congr fun x => and_congr (agree i x ia) (agree l x la)
  · rw [ssat_nor_l J Z pr ev rd op ap,ssat_nor_l J Z pr ev rd op gp]
    exact not_congr (or_congr (prev ir ap gp agree) (prev lr ap gp agree))
  · have transfer {a g} (ap : M.mem a P) (gp : M.mem g P) (ag : Senv_agree_d J A a g)
        (yes : ∃ x h, M.mem x W ∧ Senv_update_d J a i x h ∧ Ssat_d J W S P F m l h) :
        ∃ x k, M.mem x W ∧ Senv_update_d J g i x k ∧ Ssat_d J W S P F m l k := by
      obtain ⟨x,h,xw,uh,sat⟩ := yes
      obtain ⟨k,uk,_⟩ := senv_update_exists_l J Z (stable g gp).1 iw xw
      exact ⟨x,k,xw,uk,(prev lr ((stable a ap).2 i iw x xw h uh)
        ((stable g gp).2 i iw x xw k uk) (ag.update_l J uh uk)).mp sat⟩
    rw [ssat_exists_l J Z pr ev rd op ap,ssat_exists_l J Z pr ev rd op gp]
    exact ⟨transfer ap gp agree,transfer gp ap (agree.symm_l J)⟩

set_option maxHeartbeats 4400000 in
theorem gh_pivot_atomic_value {m F S H i j u₀ b₀ : M.Domain}
    (hw : M.IsOmega w) (pr : Sfm_d J w m F) (jm : M.mem j m)
    (ev₀ : Seval_d J W S P F m H)
    (stable : ∀ a, M.mem a P → M.IsSetFunctionFromTo J a w W ∧
      ∀ k, M.mem k w → ∀ z, M.mem z W → ∀ b', Senv_update_d J a k z b' → M.mem b' P)
    (bp : M.mem b P) (b₀p : M.mem b₀ P)
    (fu : M.IsSetFunctionFromTo J u w V)
    (move : ∀ n, M.mem n w → ∀ z, M.mem z V → Rd_entry_d n z u →
      ∃ z₀, Rd_entry_d z z₀ e ∧ Rd_entry_d n z₀ u₀)
    (up : Senv_update_d J u i v b) (up₀ : Senv_update_d J u₀ i v b₀)
    (pos : Ssat_d J W S P F m j b) (neg : ¬ Ssat_d J W S P F m j b₀) :
    ∃ n z z₀, M.mem n w ∧ n ≠ i ∧
      (∃ row, (row = j ∨ M.mem row j) ∧ GhPivotAtomicRead Z F row n) ∧
      M.mem z V ∧ Rd_entry_d n z u ∧ Rd_entry_d z z₀ e ∧ z ≠ z₀ := by
  classical
  have fb := (stable b bp).1
  have fb₀ := (stable b₀ b₀p).1
  obtain ⟨s,sw,bound⟩ := sbound_exists_l J Z hw pr
  obtain ⟨cut,succCut,cutw⟩ := hw.1.2 j ((hw.isOrdinal K).transitive m pr.1 j jm)
  obtainₛ A,read := ⟪n ∈ w | ∀ y,
    rd_entry0_sat_l(n,y,b) ↔ rd_entry0_sat_l(n,y,b₀)⟫
  have agree : Senv_agree_d J A b b₀ := fun n y nA => ((read n).mp nA).2 y
  apply Classical.byContradiction
  intro none
  apply neg
  refine (gh_pivot_atomic_support Z pr ev₀ stable ((hw.isOrdinal K).mem cutw).transitive
    jm succCut.predecessor_mem ?_ bp b₀p agree).mp pos
  intro row n rowCut atom
  have le : row = j ∨ M.mem row j :=
    ((succCut row).mp rowCut).elim Or.inr (fun eq => Or.inl (Z.1.eq_of_same_members row j eq))
  have occ : ∃ l, (l = j ∨ M.mem l j) ∧ GhPivotAtomicRead Z F l n := ⟨row,le,atom⟩
  have nw : M.mem n w := by
    obtain ⟨inst,other,ri,(memOp|eqOp)|(memOp|eqOp)⟩ := atom
    · exact (hw.isOrdinal K).transitive s sw n (bound.operands_l J ri memOp).1
    · exact (hw.isOrdinal K).transitive s sw n (bound.operands_l J ri eqOp).1
    · exact (hw.isOrdinal K).transitive s sw n (bound.operands_l J ri memOp).2
    · exact (hw.isOrdinal K).transitive s sw n (bound.operands_l J ri eqOp).2
  refine (read n).mpr ⟨nw,?_⟩
  intro y
  by_cases ni : n = i
  · have left := (up.2 n v).mpr (.inl ⟨ni,rfl⟩)
    have right := (up₀.2 n v).mpr (.inl ⟨ni,rfl⟩)
    exact ⟨fun h => (fb.1.2 n v y left h) ▸ right,
      fun h => (fb₀.1.2 n v y right h) ▸ left⟩
  · obtain ⟨z,zv,nz⟩ := fu.2.2 n nw
    obtain ⟨z₀,ez,nz₀⟩ := move n nw z zv nz
    have same : z = z₀ := Classical.byContradiction fun ne =>
      none ⟨n,z,z₀,nw,ni,occ,zv,nz,ez,ne⟩
    subst z₀
    have left := (up.2 n z).mpr (.inr ⟨ni,nz⟩)
    have right := (up₀.2 n z).mpr (.inr ⟨ni,nz₀⟩)
    exact ⟨fun h => (fb.1.2 n z y left h) ▸ right,
      fun h => (fb₀.1.2 n z y right h) ▸ left⟩


#print axioms gh_pivot_atomic_value
#print axioms gh_pivot_atomic_support
end UltimateL.Intro.RankMarker
