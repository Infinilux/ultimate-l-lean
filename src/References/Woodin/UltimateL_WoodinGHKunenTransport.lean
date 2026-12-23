import UltimateL_WoodinGHKunenOD

/-! Countably complete measures and OD transport along an OD
injection. Only the image measure is on an ordinal. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {ω X κ U V f : M.Domain} (push : Ed_push_d (M := M) X κ U f V)

include Z push in
theorem gh_push_cc (fn : Fn0_d X κ f) (cc : FilterZF.Cc_d ω X U) : FilterZF.Cc_d ω κ V := by
  intro F ff
  obtainₛ (point) G,fg,read := ⟪i ∈ ω ↦ B ∈ U | ∃ A, rd_entry0_sat_l(i,A,F) ∧
    FilterZF.Pull_d(X,f,A,B)⟫ using J
  case value =>
    intro i iw
    obtain ⟨A,av,ia⟩ := ff.2.1 i iw
    obtain ⟨_,B,bu,pre⟩ := (push A).mp av
    refine ⟨B,bu,⟨A,ia,pre⟩,?_⟩
    rintro L ⟨C,ic,h⟩
    obtain rfl := (fn0_function_l K ff).1.2 _ _ _ ia ic
    exact Z.1.eq_of_same_members B L fun x => (pre x).trans (h x).symm
  obtain ⟨x,xx,all⟩ := cc G (fn0_of_function_l K fg)
  obtain ⟨y,yk,xy⟩ := fn.2.1 x xx
  refine ⟨y,yk,?_⟩
  intro i A iw ia
  obtain ⟨B,_,ib⟩ := fg.2.2 i iw
  obtain ⟨_,C,ic,pre⟩ := (read i B).mp ib
  obtain rfl := (fn0_function_l K ff).1.2 _ _ _ ia ic
  obtain ⟨_,z,za,xz⟩ := (pre x).mp (all i B iw ib)
  exact (fn0_function_l K fn).1.2 _ _ _ xz xy ▸ za

set_predicate GhReverse / ghReverse_m (X f V U) in M :=
  ⟪∀ A, A ∈ U ↔ A ⊆ X ∧ ∃ B ∈ V, FilterZF.Pull_d(X,f,B,A)⟫

include Z push in
theorem gh_push_reverse (inj : M.IsSetInjectionFromTo J f X κ)
    (ultra : Maximal_d (ℳ := M) X U) : GhReverse (M := M) X f V U := by
  intro A
  constructor
  · intro au
    have sub := ultra.1.1 A au
    obtainₛ B,h := ⟪i ∈ κ | ∃ x ∈ A, rd_entry0_sat_l(x,i,f)⟫
    have pre : FilterZF.Pull_d (M := M) X f B A := by
      intro x
      constructor
      · intro xa
        obtain ⟨i,ik,xi⟩ := inj.1.2.2 x (sub x xa)
        exact ⟨sub x xa,i,(h i).mpr ⟨ik,x,xa,xi⟩,xi⟩
      · rintro ⟨_,i,ib,xi⟩
        obtain ⟨_,y,ya,yi⟩ := (h i).mp ib
        exact inj.2 y x i yi xi ▸ ya
    exact ⟨sub,B,(push B).mpr ⟨fun i hi => ((h i).mp hi).1,A,au,pre⟩,pre⟩
  · rintro ⟨_,B,bv,pre⟩
    exact (push.member_l Z.1 ((push B).mp bv).1 pre).mp bv

include Z push in
theorem gh_push_od (hw : M.IsOmega ω) (xo : Od_d X) (fo : Od_d f) (vo : Od_d V)
    (inj : M.IsSetInjectionFromTo J f X κ) (ultra : Maximal_d (ℳ := M) X U) : Od_d U := by
  let φ : UnarySchema 3 := ⟨closedₛ ghReverse_m (.bound 1) (.bound 2) (.bound 3) .newest⟩
  let ρ : Env M 3 := ⟨fun i => [X,f,V].get i,fun _ => X⟩
  have law := gh_push_reverse Z push inj ultra
  apply gh_od_from_parameters Z hw φ ρ (Fin.cases xo (Fin.cases fo (Fin.cases vo (fun i => i.elim0))))
  intro W
  have read : φ.denote ρ W ↔ GhReverse (M := M) X f V W := by
    simp only [φ,schema_eval,ghReverse_sat_l Z.1]
    rfl
  exact read.trans ⟨fun r => Z.1.eq_of_same_members W U fun p => (r p).trans (law p).symm,
    fun eq => eq.symm ▸ law⟩

#print axioms gh_push_cc
#print axioms gh_push_reverse
#print axioms gh_push_od
end UltimateL.Intro.RankMarker
