import UltimateL_WoodinIssue30PresentedRank
/-!
# Issue 30: obtain the old presentation by collapsing exactly ξ+1

The injection is obtained by least occurrence, so presentation
requires only ZF. The constant labels below are bookkeeping for a
reference order. They are not claimed to be labels of S.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.RankMarker
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)


theorem issue30_least_occurrence {w δ g : M.Domain} (hw : M.IsOmega w)
    (fg : Structure.IsSetFunctionFromTo I g w δ) (onto : Structure.IsSetSurjectiveOnto I g w δ) :
    M.CardinalLessOrEqual I δ w := by
  obtainₛ (point) f, fn, read := ⟪a ∈ δ ↦ i ∈ w |
    entry_sat_l(i,a,g) ∧ (∀ j ∈ i, ¬ entry_sat_l(j,a,g))⟫ using I
  case value =>
    intro a ad
    obtainₛ Y, mem := ⟪j ∈ w | entry_sat_l(j,a,g)⟫
    obtain ⟨m,mw,ma⟩ := onto _ ad
    obtain ⟨i,iy,least⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z) ⟨m,(mem m).mpr ⟨mw,ma⟩⟩
    obtain ⟨iw,ia⟩ := (mem i).mp iy
    have low j (ji : M.mem j i) (ja : Entry_d M j a g) :=
      least j ((mem j).mpr ⟨fg.input_mem_of_pairMember ja,ja⟩) ji
    refine ⟨i,iw,⟨ia,low⟩,?_⟩
    rintro j ⟨ja,lower⟩
    rcases (hw.isOrdinal (ZF.modelsKP Z)).compare_eq_l Z.1 iw (fg.input_mem_of_pairMember ja)
        with eq|lt|gt
    · exact eq
    · exact (lower _ lt ia).elim
    · exact (low _ gt ja).elim
  exact ⟨f,fn,fun a b i ai bi => fg.1.2 i a b ((read _ _).mp ai).2.1 ((read _ _).mp bi).2.1⟩

set_option maxHeartbeats 1000000 in
theorem issue30_present_ordinal {w h ξ δ : M.Domain}
    (fh : Structure.IsSetFunctionFromTo I h w w)
    (ox : M.IsOrdinal ξ) (su : M.SuccessorOf δ ξ) (small : M.CardinalLessOrEqual I δ w) :
    ∃ B T D b, Issue30Frame Z w B T D ∧ Issue30Index Z B T ξ b := by
  obtain ⟨e,fn,inj⟩ := small
  have od := KP.successor_isOrdinal (ZF.modelsKP Z) ox su
  obtainₛ B, mem := ⟪i ∈ w | ∃ α ∈ δ, entry_sat_l(α,i,e)⟫
  have fe : Structure.IsSetFunctionFromTo I e δ B := by
    refine ⟨fn.1,fn.2.1,?_⟩
    intro α ad
    obtain ⟨i,iw,ai⟩ := fn.2.2 _ ad
    exact ⟨i,(mem i).mpr ⟨iw,α,ad,ai⟩,ai⟩
  obtainₛ T, rel, read := ⟪i, j ∈ B | ∃ α β, entry_sat_l(α,i,e) ∧ entry_sat_l(β,j,e) ∧ α ∈ β⟫ using I
  obtain ⟨P,ps⟩ := ZF.exists_functionSpace Z I w w
  obtainₛ (point) D, fd, lab := ⟪i ∈ B ↦ z ∈ P | z = h⟫ using I
  case bound =>
    exact fun _ _ _ eq => eq.symm ▸ (ps h).mpr fh
  have edge {α β i j} (ai : Entry_d M α i e) (bj : Entry_d M β j e) :
      Entry_d M i j T ↔ M.mem α β := by
    constructor
    · intro ij
      obtain ⟨_,_,a,b,ai',bj',ab⟩ := (read i j).mp ij
      obtain rfl := inj _ _ _ ai ai'
      obtain rfl := inj _ _ _ bj bj'
      exact ab
    · intro ab
      exact (read i j).mpr ⟨fe.output_mem_of_pairMember ai,fe.output_mem_of_pairMember bj,α,β,ai,bj,ab⟩
  obtain ⟨b,_,xb⟩ := fe.2.2 ξ su.predecessor_mem
  refine ⟨B,T,D,b,⟨fun i ib => ((mem i).mp ib).1,rel.1,
    fun i j ij => ⟨((read _ _).mp ij).1,((read _ _).mp ij).2.1⟩,
    ?_,?_,?_,fd.1,fd.2.1,?_⟩,ox,δ,e,su,fe,xb,?_⟩
  · intro i ib ii
    obtain ⟨_,α,_,ai⟩ := (mem i).mp ib
    exact KP.mem_irrefl_d (ZF.modelsKP Z) α ((edge ai ai).mp ii)
  · intro i ib j jb
    obtain ⟨_,α,ad,ai⟩ := (mem i).mp ib
    obtain ⟨_,β,bd,bj⟩ := (mem j).mp jb
    rcases od.compare_eq_l Z.1 ad bd with eq|ab|ba
    · subst β
      exact .inl (fn.1.2 _ _ _ ai bj)
    · exact .inr (.inl ((edge ai bj).mpr ab))
    · exact .inr (.inr ((edge bj ai).mpr ba))
  · intro i ib j jb k kb ij jk
    obtain ⟨_,α,_,ai⟩ := (mem i).mp ib
    obtain ⟨_,β,_,bj⟩ := (mem j).mp jb
    obtain ⟨_,γ,gd,ck⟩ := (mem k).mp kb
    exact (edge ai ck).mpr ((od.mem gd).transitive β ((edge bj ck).mp jk) α ((edge ai bj).mp ij))
  · intro i z iz
    obtain rfl := ((lab i z).mp iz).2
    exact fh
  · intro α _ i _ ai j jb
    obtain ⟨_,β,_,bj⟩ := (mem j).mp jb
    constructor
    · exact fun ji => ⟨β,(edge bj ai).mp ji,bj⟩
    · rintro ⟨γ,ga,cj⟩
      exact (edge cj ai).mpr ga

theorem issue30_countable_rank_down {N : Structure.{0}} (ZN : N.Models ZF) (k : FullMap M N)
    {w L S h ξ δ : M.Domain} (hw : M.IsOmega w) (space : Fseq_space_d I w w L)
    (dc : Dc_d I w) (typed : Issue30Typed Z w S) (closed : Issue30Closed (M:=M) w S)
    (fh : Structure.IsSetFunctionFromTo I h w w) (ox : M.IsOrdinal ξ) (su : M.SuccessorOf δ ξ)
    (small : M.CardinalLessOrEqual I δ w)
    {y : N.Domain} (upper : Issue30AtRank ZN (k.map w) (k.map S) (k.map h) (k.map ξ) y) :
    ∃ z, Issue30AtRank Z w S h ξ z := by
  obtain ⟨B,T,D,b,frame,index⟩ := issue30_present_ordinal Z fh ox su small
  exact issue30_presented_rank_down Z ZN k hw space dc typed closed fh frame index upper

#print axioms issue30_least_occurrence
#print axioms issue30_present_ordinal
#print axioms issue30_countable_rank_down
end UltimateL.Intro.WeakCollapse
