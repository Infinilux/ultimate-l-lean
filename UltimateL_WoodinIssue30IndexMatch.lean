import UltimateL_WoodinIssue30WitnessDown
/-!
# Issue 30: recover an actual ordinal index from the finite matching test
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.RankMarker
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)


set_option maxHeartbeats 1200000 in
theorem issue30_index_via_alignment {w A R F B T D U V a b ξ : M.Domain}
    (fl : Issue30Frame Z w A R F) (fr : Issue30Frame Z w B T D)
    (aa : M.mem a A) (index : Issue30Index Z B T ξ b)
    (fu : Structure.IsSetFunctionFromTo I U w w)
    (fv : Structure.IsSetFunctionFromTo I V w w)
    (ok : Issue30Align (M:=M) w a b R T U V) :
    Issue30Index Z A R ξ a := by
  obtain ⟨δ,g,su,fg,_,_,ord,pred⟩ := issue30_index_order Z fr index
  have move {i j u} (ix : M.mem i ξ) (ij : Entry_d M i j g) (ju : Entry_d M j u V) :
      Entry_d M u a R ∧ Entry_d M u j U :=
    (ok.1 u (fv.output_mem_of_pairMember ju) j (fv.input_mem_of_pairMember ju)).mpr
      ⟨(pred j (fg.output_mem_of_pairMember ij)).mpr ⟨i,ix,ij⟩,ju⟩
  obtainₛ (point) f, fn, read := ⟪i ∈ δ ↦ u ∈ A |
      (i ∈ ξ ∧ ∃ j, entry_sat_l(i,j,g) ∧ entry_sat_l(j,u,V)) ∨ (i = ξ ∧ u = a)⟫ using I
  case value =>
    intro i id'
    rcases (su i).mp id' with ix|same
    · obtain ⟨j,jb,ij⟩ := fg.2.2 i id'
      obtain ⟨u,_,ju⟩ := fv.2.2 j (fr.1 j jb)
      refine ⟨u,(fl.2.2.1 u a (move ix ij ju).1).1,.inl ⟨ix,j,ij,ju⟩,?_⟩
      rintro r (⟨_,k,ik,kr⟩|⟨eq,_⟩)
      · obtain rfl := fg.1.2 _ _ _ ij ik
        exact fv.1.2 _ _ _ ju kr
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) ξ (eq ▸ ix)).elim
    · have eq := Z.1.eq_of_same_members _ _ same
      subst i
      refine ⟨a,aa,.inr ⟨rfl,rfl⟩,?_⟩
      rintro r (⟨ix,_⟩|⟨_,ra⟩)
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) ξ ix).elim
      · exact ra.symm
  have top := (read ξ a).mpr ⟨su.predecessor_mem,.inr ⟨rfl,rfl⟩⟩
  have matchAt {i u} (ix : M.mem i ξ) (iu : Entry_d M i u f) :
      Entry_d M u a R ∧ ∃ j, Entry_d M i j g ∧ Entry_d M u j U := by
    rcases ((read i u).mp iu).2 with ⟨_,j,ij,ju⟩|⟨eq,_⟩
    · exact ⟨(move ix ij ju).1,j,ij,(move ix ij ju).2⟩
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) ξ (eq ▸ ix)).elim
  have below (u) (ua : M.mem u A) : Entry_d M u a R ↔ ∃ i, M.mem i ξ ∧ Entry_d M i u f := by
    constructor
    · intro lt
      obtain ⟨j,jw,uj⟩ := fu.2.2 u (fl.1 u ua)
      obtain ⟨jb,ju⟩ := (ok.1 u (fl.1 u ua) j jw).mp ⟨lt,uj⟩
      obtain ⟨i,ix,ij⟩ := (pred j (fr.2.2.1 j b jb).1).mp jb
      exact ⟨i,ix,(read i u).mpr ⟨(su i).mpr (.inl ix),.inl ⟨ix,j,ij,ju⟩⟩⟩
    · rintro ⟨i,ix,iu⟩
      exact (matchAt ix iu).1
  have cmp {i l u s} (ix : M.mem i ξ) (lx : M.mem l ξ)
      (iu : Entry_d M i u f) (ls : Entry_d M l s f) :
      M.mem i l ↔ Entry_d M u s R := by
    obtain ⟨ua,j,ij,uj⟩ := matchAt ix iu
    obtain ⟨sa,k,lk,sk⟩ := matchAt lx ls
    exact (ord i l j k ij lk).trans (ok.2 u (fu.input_mem_of_pairMember uj)
      j (fu.output_mem_of_pairMember uj) s (fu.input_mem_of_pairMember sk)
      k (fu.output_mem_of_pairMember sk) ua uj sa sk).symm
  refine ⟨index.1,δ,f,su,fn,top,?_⟩
  intro i id' u ua iu s sa
  rcases (su i).mp id' with ix|same
  · constructor
    · intro lt
      have prior := fl.2.2.2.2.2.1 s sa u ua a aa lt (matchAt ix iu).1
      obtain ⟨l,lx,ls⟩ := (below s sa).mp prior
      exact ⟨l,(cmp lx ix ls iu).mpr lt,ls⟩
    · rintro ⟨l,li,ls⟩
      exact (cmp (index.1.transitive i ix l li) ix ls iu).mp li
  · have eq := Z.1.eq_of_same_members _ _ same
    subst i
    obtain rfl := fn.1.2 _ _ _ top iu
    exact below s sa

#print axioms issue30_index_via_alignment
end UltimateL.Intro.WeakCollapse
