import UltimateL_WoodinIssue30BadRows

/-!
# Issue 30: from equal marked ranks to two total matching words

Use the two actual enumerations of the same ordinal interval.
The maps are total on ω (identity off the strict predecessor sets).
This does not require choosing representatives of an external
well-order. Every slot is determined in the object model.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.RankMarker
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)


private theorem issue30_fill_map {w ξ A B R a f g δ η : M.Domain}
    (asub : M.MemberSubset A w) (bsub : M.MemberSubset B w)
    (typed : ∀ i j, Entry_d M i j R → M.mem i A ∧ M.mem j A)
    (lf : Structure.IsSetFunctionFromTo I f δ A) (inj : Structure.IsSetInjective I f)
    (rg : Structure.IsSetFunctionFromTo I g η B) (su : M.SuccessorOf η ξ)
    (left : ∀ i, M.mem i A → (Entry_d M i a R ↔ ∃ k, M.mem k ξ ∧ Entry_d M k i f)) :
    ∃ U, Structure.IsSetFunctionFromTo I U w w ∧
      ∀ k i j, M.mem k ξ → Entry_d M k i f → Entry_d M k j g → Entry_d M i j U := by
  obtainₛ (point) U, fn, read := ⟪i ∈ w ↦ j ∈ w |
    (∃ k ∈ ξ, entry_sat_l(k,i,f) ∧ entry_sat_l(k,j,g)) ∨
      (¬ entry_sat_l(i,a,R) ∧ i = j)⟫ using I
  case value =>
    intro i iw
    by_cases ia : Entry_d M i a R
    · obtain ⟨k,kx,fk⟩ := (left i (typed i a ia).1).mp ia
      obtain ⟨j,jb,gk⟩ := rg.2.2 k ((su k).mpr (.inl kx))
      refine ⟨j,bsub j jb,.inl ⟨k,kx,fk,gk⟩,?_⟩
      rintro v (⟨l,_,fl,gl⟩ | ⟨no,_⟩)
      · obtain rfl := inj l k i fl fk
        exact rg.1.2 _ _ _ gk gl
      · exact (no ia).elim
    · refine ⟨i,iw,.inr ⟨ia,rfl⟩,?_⟩
      rintro v (⟨l,lx,fl,_⟩ | ⟨_,eq⟩)
      · exact (ia ((left _ (lf.output_mem_of_pairMember fl)).mpr ⟨l,lx,fl⟩)).elim
      · exact eq
  exact ⟨U,fn,fun k i j kx fk gk => (read i j).mpr
    ⟨asub i (lf.output_mem_of_pairMember fk),.inl ⟨k,kx,fk,gk⟩⟩⟩

set_option maxHeartbeats 1000000 in
theorem issue30_make_alignment {w ξ A B R T F D a b : M.Domain}
    (fl : Issue30Frame Z w A R F) (fr : Issue30Frame Z w B T D)
    (left : Issue30Index Z A R ξ a) (right : Issue30Index Z B T ξ b) :
    ∃ U V, Structure.IsSetFunctionFromTo I U w w ∧
      Structure.IsSetFunctionFromTo I V w w ∧ Issue30Align (M:=M) w a b R T U V := by
  obtain ⟨δ,f,sf,lf,fi,_,fo,fp⟩ := issue30_index_order Z fl left
  obtain ⟨η,g,sg,rg,gi,_,go,gp⟩ := issue30_index_order Z fr right
  obtain ⟨U,fu,move⟩ := issue30_fill_map Z fl.1 fr.1 fl.2.2.1 lf fi rg sg fp
  obtain ⟨V,fv,back⟩ := issue30_fill_map Z fr.1 fl.1 fr.2.2.1 rg gi lf sf gp
  have matched {i j} (ia : Entry_d M i a R) (ij : Entry_d M i j U) :
      ∃ k, M.mem k ξ ∧ Entry_d M k i f ∧ Entry_d M k j g := by
    obtain ⟨k,kx,fk⟩ := (fp _ (fl.2.2.1 i a ia).1).mp ia
    obtain ⟨t,_,gk⟩ := rg.2.2 k ((sg k).mpr (.inl kx))
    exact ⟨k,kx,fk,fu.1.2 i t j (move _ _ _ kx fk gk) ij ▸ gk⟩
  refine ⟨U,V,fu,fv,?_,?_⟩
  · intro i _ j _
    constructor
    · rintro ⟨ia,ij⟩
      obtain ⟨k,kx,fk,gk⟩ := matched ia ij
      exact ⟨(gp _ (rg.output_mem_of_pairMember gk)).mpr ⟨k,kx,gk⟩,back _ _ _ kx gk fk⟩
    · rintro ⟨jb,ji⟩
      obtain ⟨k,kx,gk⟩ := (gp _ (fr.2.2.1 j b jb).1).mp jb
      obtain ⟨r,ra,fk⟩ := lf.2.2 k ((sf k).mpr (.inl kx))
      obtain rfl := fv.1.2 j r i (back _ _ _ kx gk fk) ji
      exact ⟨(fp _ ra).mpr ⟨k,kx,fk⟩,move _ _ _ kx fk gk⟩
  · intro i _ j _ l _ r _ ia ij la lr
    obtain ⟨k,_,fk,gk⟩ := matched ia ij
    obtain ⟨m,_,fm,gm⟩ := matched la lr
    exact (fo _ _ _ _ fk fm).symm.trans (go _ _ _ _ gk gm)

#print axioms issue30_make_alignment
end UltimateL.Intro.WeakCollapse
