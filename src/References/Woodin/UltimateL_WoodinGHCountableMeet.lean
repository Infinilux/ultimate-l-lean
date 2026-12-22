import UltimateL_WoodinGHWeakToStrong

/-! Countable closure and stabilization for the ultrafilters
used twice in the construction of a weakly homogeneous tree. -/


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

include Z ultra cc in
theorem gh_countable_meet (fn : Fn0_d w U F) :
    ∃ B, M.mem B U ∧ ∀ a, M.mem a B → ∀ i E, Rd_entry_d i E F → M.mem a E := by
  obtainₛ B,h := ⟪a ∈ D | Ed_all_d(w,U,F,a)⟫
  refine ⟨B,?_,fun a ab i E ie =>
    ((h a).mp ab).2 i (fn.bound_l ie).1 E (fn.bound_l ie).2 ie⟩
  apply Classical.byContradiction
  intro neg
  obtainₛ X,pow := ⟪𝒫(D)⟫
  obtainₛ C,cut := ⟪a ∈ D | a ∉ B⟫
  have cu := (maximal_decides_d K pow ultra (show M.MemberSubset B D from
    fun a ab => ((h a).mp ab).1) cut).resolve_left neg
  obtainₛ (point) g,gf,read := ⟪i ∈ w ↦ A ∈ U | ∃ E, rd_entry0_sat_l(i,E,F) ∧
    ∀ a, a ∈ A ↔ a ∈ C ∧ a ∈ E⟫ using J
  case value =>
    intro i iw
    obtain ⟨E,eu,ie⟩ := fn.2.1 i iw
    obtainₛ A,test := ⟪a ∈ C | a ∈ E⟫
    obtain ⟨W,wu,wc,we⟩ := ultra.1.2.2.2 C E cu eu
    have au := ultra.1.2.2.1 W A wu (fun a aw => (test a).mpr ⟨wc a aw,we a aw⟩)
      (fun a ah => ultra.1.1 C cu a ((test a).mp ah).1)
    refine ⟨A,au,⟨E,ie,test⟩,?_⟩
    rintro B' ⟨E',ie',test'⟩
    obtain rfl := (fn0_function_l K fn).1.2 _ _ _ ie ie'
    exact Z.1.eq_of_same_members _ _ fun a => (test a).trans (test' a).symm
  obtain ⟨a,ad,meet⟩ := cc g (fn0_of_function_l K gf)
  have both i E (iw : M.mem i w) (ie : Rd_entry_d i E F) : M.mem a C ∧ M.mem a E := by
    obtain ⟨A,_,ia⟩ := gf.2.2 i iw
    obtain ⟨_,E',ie',test⟩ := (read i A).mp ia
    obtain rfl := (fn0_function_l K fn).1.2 _ _ _ ie ie'
    exact (test a).mp (meet i A iw ia)
  by_cases ne : ∃ i, M.mem i w
  · obtain ⟨i,iw⟩ := ne
    obtain ⟨E,_,ie⟩ := fn.2.1 i iw
    exact ((cut a).mp (both i E iw ie).1).2
      ((h a).mpr ⟨ad,fun j jw B _ jb => (both j B jw jb).2⟩)
  obtain ⟨c,hc⟩ := ultra.2.1 C cu
  exact ((cut c).mp hc).2 ((h c).mpr ⟨ultra.1.1 C cu c hc,fun i iw => (ne ⟨i,iw⟩).elim⟩)

include Z ultra cc in
theorem gh_stable_digit (su : M.mem S U)
    (cover : ∀ a, M.mem a S → ∃ i, M.mem i w ∧ Rd_entry_d a i F) :
    ∃ i, M.mem i w ∧ ∃ B, M.mem B U ∧ ∀ a, M.mem a B → Rd_entry_d a i F := by
  apply Classical.byContradiction
  intro no
  obtainₛ P,pow := ⟪𝒫(D)⟫
  obtainₛ (point) g,gf,read := ⟪i ∈ w ↦ A ∈ U | ∀ a, a ∈ A ↔
    a ∈ D ∧ ¬ rd_entry0_sat_l(a,i,F)⟫ using J
  case value =>
    intro i iw
    obtainₛ X,h := ⟪a ∈ D | rd_entry0_sat_l(a,i,F)⟫
    obtainₛ A,c := ⟪a ∈ D | a ∉ X⟫
    have au := (maximal_decides_d K pow ultra (show M.MemberSubset X D from
      fun a ax => ((h a).mp ax).1) c).resolve_left fun xu =>
        no ⟨i,iw,X,xu,fun a ax => ((h a).mp ax).2⟩
    have law a := (c a).trans (and_congr_right fun ad =>
      not_congr ((h a).trans (and_iff_right ad)))
    exact ⟨A,au,law,fun B k => Z.1.eq_of_same_members _ _ fun a => (law a).trans (k a).symm⟩
  obtain ⟨B,bu,hit⟩ := gh_countable_meet Z ultra cc (fn0_of_function_l K gf)
  obtain ⟨C,cu,cs,cb⟩ := ultra.1.2.2.2 S B su bu
  obtain ⟨a,ac⟩ := ultra.2.1 C cu
  obtain ⟨i,iw,ai⟩ := cover a (cs a ac)
  obtain ⟨A,_,ia⟩ := gf.2.2 i iw
  exact (((read i A).mp ia).2 a |>.mp (hit a (cb a ac) i A ia)).2 ai

#print axioms gh_countable_meet
#print axioms gh_stable_digit
end UltimateL.Intro.RankMarker
