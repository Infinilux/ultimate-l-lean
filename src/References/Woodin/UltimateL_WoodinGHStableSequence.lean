import UltimateL_WoodinGHCountableMeet

/-! A function taking values in sequences from an internally
countable set is constant on a large set. No enumeration of the
whole function space or choice of a representative is needed. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
open UltimateL.Intro.WeakCollapse
variable {w R D U V P θ Q H T X Y S L G A B C I F E N n m i x y a b : M.Domain}
    (hw : M.IsOmega w) (dc : Dc_d J w)
    (ultra : Maximal_d (ℳ := M) D U) (cc : FilterZF.Cc_d w D U)

set_predicate GhConstantDigit / ghConstantDigit_m (A F L i B) in M :=
  ⟪∃ j, ∀ a ∈ B, a ∈ A ∧ ∃ N X, rd_entry0_sat_l(a,N,F) ∧
    rd_entry0_sat_l(i,X,N) ∧ rd_entry0_sat_l(X,j,L)⟫

include ultra cc in
theorem gh_digit_set (au : M.mem A U) (inj : M.IsSetInjectionFromTo J L X w)
    (seq : ∀ a, M.mem a A → ∃ N, Rd_entry_d a N F ∧ Fn0_d w X N)
    (iw : M.mem i w) :
    ∃ B, M.mem B U ∧ GhConstantDigit (M := M) A F L i B := by
  obtainₛ W,un := ⟪A ∪ w⟫
  obtainₛ H,_rel,h := ⟪a,j ∈ W | a ∈ A ∧ ∃ N Y, rd_entry0_sat_l(a,N,F) ∧
    rd_entry0_sat_l(i,Y,N) ∧ rd_entry0_sat_l(Y,j,L)⟫ using J
  have all a (aa : M.mem a A) : ∃ j, M.mem j w ∧ Rd_entry_d a j H := by
    obtain ⟨N,an,fn⟩ := seq a aa
    obtain ⟨Y,yx,iy⟩ := fn.2.1 i iw
    obtain ⟨j,jw,yj⟩ := inj.1.2.2 Y yx
    exact ⟨j,jw,(h a j).mpr ⟨(un a).mpr (.inl aa),(un j).mpr (.inr jw),aa,N,Y,an,iy,yj⟩⟩
  obtain ⟨j,_,B,bu,hit⟩ := gh_stable_digit Z ultra cc au all
  exact ⟨B,bu,j,fun a ab => ((h a j).mp (hit a ab)).2.2⟩

include hw dc ultra cc in
theorem gh_stable_sequence (au : M.mem A U) (pool : GhCountedPool (M := M) w X)
    (seq : ∀ a, M.mem a A → ∃ N, Rd_entry_d a N F ∧ Fn0_d w X N)
    (single : ∀ a N N', Rd_entry_d a N F → Rd_entry_d a N' F → N = N') :
    ∃ B N, M.mem B U ∧ M.MemberSubset B A ∧ ∀ a, M.mem a B → Rd_entry_d a N F := by
  obtain ⟨L,lf,unique⟩ := pool
  have inj : M.IsSetInjectionFromTo J L X w := ⟨fn0_function_l K lf,unique⟩
  obtainₛ Y,un := ⟪w ∪ U⟫
  obtainₛ R',_rel,read := ⟪i,B ∈ Y | GhConstantDigit(A,F,L,i,B)⟫ using J
  have total i (iw : M.mem i w) : ∃ B, M.mem B U ∧ Rd_entry_d i B R' := by
    obtain ⟨B,bu,h⟩ := gh_digit_set Z ultra cc au inj seq iw
    exact ⟨B,bu,(read i B).mpr ⟨(un i).mpr (.inl iw),(un B).mpr (.inr bu),h⟩⟩
  obtain ⟨g,gf,pick⟩ := dc_uniformize_l Z hw dc total
  obtain ⟨C,cu,meet⟩ := gh_countable_meet Z ultra cc gf
  obtain ⟨B,bu,ba,bc⟩ := ultra.1.2.2.2 A C au cu
  obtain ⟨a,ab⟩ := ultra.2.1 B bu
  obtain ⟨N,an,nf⟩ := seq a (ba a ab)
  refine ⟨B,N,bu,ba,?_⟩
  intro b bb
  obtain ⟨M',bm,mf⟩ := seq b (ba b bb)
  have eq i (iw : M.mem i w) : ∃ V, Rd_entry_d i V N ∧ Rd_entry_d i V M' := by
    obtain ⟨E,_,ie⟩ := gf.2.1 i iw
    obtain ⟨_,_,j,h⟩ := (read i E).mp (pick i E ie)
    obtain ⟨_,_,V,av,iv,vj⟩ := h a (meet a (bc a ab) i E ie)
    obtain ⟨_,_,W,bw,iw',wj⟩ := h b (meet b (bc b bb) i E ie)
    obtain rfl := single _ _ _ an av
    obtain rfl := single _ _ _ bm bw
    obtain rfl := unique V W j vj wj
    exact ⟨V,iv,iw'⟩
  have same : N = M' := by
    apply (fn0_function_l K nf).1.1.eq_of_pairMember_iff Z.1 (fn0_function_l K mf).1.1
    intro i V
    constructor
    · intro iv
      obtain ⟨W,iw,h⟩ := eq i (nf.bound_l iv).1
      exact (fn0_function_l K nf).1.2 _ _ _ iw iv ▸ h
    · intro iv
      obtain ⟨W,h,iw⟩ := eq i (mf.bound_l iv).1
      exact (fn0_function_l K mf).1.2 _ _ _ iw iv ▸ h
  exact same.symm ▸ bm

#print axioms gh_digit_set
#print axioms gh_stable_sequence
end UltimateL.Intro.RankMarker
