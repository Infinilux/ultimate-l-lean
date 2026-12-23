import UltimateL_WoodinGHHfCriterion

/-! Encode a parameter list bounded by ω+1 by a list of naturals.
All lengths and indices are internal, including in nonstandard models. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative

variable {S κ B C T F X Y a b w : M.Domain}
local_alias "P₀" => ZF.models_kpi_l Z

open Pmax
variable {o d x y z u v h f g j i k l m n p s r E H R A U V D L G P : M.Domain}
variable {α β c q t Q Y' x' v' : M.Domain}

set_predicate GhTinyDigit / ghTinyDigit_m (w v y) in M :=
  ⟪(GhEqual(v,w) ∧ Formula.satisfies_isEmpty_iff(y)) ∨
    (v ∈ w ∧ Formula.satisfies_isSuccessor_iff(y,v))⟫

include Z in
theorem gh_tiny_digit (hw : M.IsOmega w) (suc : M.SuccessorOf α w) (va : M.mem v α) :
    ∃ y, M.mem y w ∧ GhTinyDigit (M:=M) w v y ∧ ∀ u, GhTinyDigit (M:=M) w v u → y = u := by
  rcases (suc v).mp va with vw|e
  · obtain ⟨y,h,yw⟩ := hw.1.2 v vw
    refine ⟨y,yw,.inr ⟨vw,h⟩,?_⟩
    rintro u (⟨rfl,_⟩|⟨_,a⟩)
    · exact (KP.mem_irrefl_d K _ vw).elim
    exact Z.1.eq_of_same_members y u fun i => (h i).trans (a i).symm
  obtain rfl := Z.1.eq_of_same_members _ _ e
  obtain ⟨o,empty,ow⟩ := hw.1.1
  refine ⟨o,ow,.inl ⟨rfl,empty⟩,?_⟩
  rintro u (⟨_,eu⟩|⟨h,_⟩)
  · exact Z.1.eq_of_same_members o u fun i => iff_of_false (empty i) (eu i)
  exact (KP.mem_irrefl_d K _ h).elim

include Z in
theorem gh_tiny_digit_inj (hw : M.IsOmega w) (a : GhTinyDigit (M:=M) w v y)
    (b : GhTinyDigit (M:=M) w u y) : v = u := by
  rcases a with ⟨eq,e⟩|⟨vw,s⟩ <;> rcases b with ⟨eq',e'⟩|⟨_,s'⟩
  · exact eq.trans eq'.symm
  · exact (e u s'.predecessor_mem).elim
  · exact (e' v s.predecessor_mem).elim
  exact Structure.SuccessorOf.predecessor_eq Z.1 ((hw.isOrdinal K).mem vw) s s'

set_predicate GhTinyWord / ghTinyWord_m (w s F) in M :=
  ⟪∀ i v, rd_entry0_sat_l(i,v,s) → ∃ y ∈ w, rd_entry0_sat_l(i,y,F) ∧ GhTinyDigit(w,v,y)⟫

theorem gh_tiny_word (hw : M.IsOmega w) (suc : M.SuccessorOf α w)
    (fs : M.IsSetFunctionFromTo J s n α) :
    ∃ F, Fn0_d n w F ∧ GhTinyWord (M:=M) w s F := by
  obtainₛ (point) F,ff,read := ⟪i ∈ n ↦ y ∈ w |
    ∃ v, rd_entry0_sat_l(i,v,s) ∧ GhTinyDigit(w,v,y)⟫ using J
  case value =>
    intro i h
    obtain ⟨v,va,iv⟩ := fs.2.2 i h
    obtain ⟨y,yw,a,un⟩ := gh_tiny_digit Z hw suc va
    refine ⟨y,yw,⟨v,iv,a⟩,?_⟩
    rintro u ⟨z,iz,d⟩
    obtain rfl := fs.1.2 i v z iv iz
    exact un u d
  refine ⟨F,fn0_of_function_l K ff,?_⟩
  intro i v iv
  obtain ⟨y,yw,a,_⟩ := gh_tiny_digit Z hw suc (fs.output_mem_of_pairMember iv)
  exact ⟨y,yw,(read i y).mpr ⟨fs.input_mem_of_pairMember iv,v,iv,a⟩,a⟩

include Z in
theorem gh_tiny_word_inj (hw : M.IsOmega w) (ff : Fn0_d n w F)
    (fs : Fn0_d n α s) (ft : Fn0_d n α t) (a : GhTinyWord (M:=M) w s F)
    (b : GhTinyWord (M:=M) w t F) : s = t := by
  apply fs.ext_l Z.1 ft
  intro i h
  obtain ⟨v,_,iv⟩ := fs.2.1 i h
  obtain ⟨u,_,iu⟩ := ft.2.1 i h
  obtain ⟨y,yw,iy,d⟩ := a i v iv
  obtain ⟨z,zw,iz,e⟩ := b i u iu
  obtain rfl := ff.2.2 i h y yw z zw iy iz
  obtain rfl := gh_tiny_digit_inj Z hw d e
  exact ⟨v,iv,iu⟩

#print axioms gh_tiny_digit
#print axioms gh_tiny_digit_inj
#print axioms gh_tiny_word
#print axioms gh_tiny_word_inj
end UltimateL.Intro.RankMarker
