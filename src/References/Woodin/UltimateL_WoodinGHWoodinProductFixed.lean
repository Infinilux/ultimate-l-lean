import UltimateL_WoodinGHWoodinProductHeight

/-! # Constant natural numbers and the constant ω have their literal values

A natural in an arbitrary (possibly nonstandard) ambient model is not
handled by external recursion. An internal least counterexample and the
no-new-members theorem from countable completeness prove pointwise fixing. -/
namespace UltimateL.Intro.RankMarker.WoodinProduct.Hod
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal FilterZF
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {I U F P w : M.Domain}
variable (hw : M.IsOmega w) (dc : Dc_d J w) (params : Fn0_d I P F) (u : Maximal_d (ℳ:=M) I U) (cc : Cc_d w I U)
local_alias "H" => model Z u.1 F
local_alias "e" => fullMap Z hw dc params u cc

set_predicate Moved / moved_m (I U F b) in M using Z.1 :=
  ⟪∃ t, ConstantValue(I,U,F,b,t) ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(b,t)⟫

include Z hw dc params u cc in
theorem constant_value_nat {a y : M.Domain} (aw : M.mem a w) (cv : ConstantValue I U F a y) : a=y := by
  apply Classical.byContradiction
  intro no
  have ow := hw.isOrdinal K
  obtainₛ B,bad := ⟪b ∈ w | Moved(I,U,F,b)⟫
  obtain ⟨b,bb,least⟩ := ow.least_eq_l Z.1 (fun x hx => ((bad x).mp hx).1) ⟨a,(bad a).mpr ⟨aw,y,cv,no⟩⟩
  obtain ⟨bw,t,bc,ne⟩ := (bad b).mp bb
  have fix {d r} (db : M.mem d b) (dr : ConstantValue I U F d r) : d=r := by
    apply Classical.byContradiction
    intro n
    have dbad := (bad d).mpr ⟨ow.transitive b bw d db,r,dr,n⟩
    rcases least d dbad with eq|bd
    · exact KP.mem_irrefl_d K d (eq ▸ db)
    · exact KP.mem_irrefl_d K b ((ow.mem bw).transitive d db b bd)
  obtain ⟨f,fr,ft⟩ := (constant_value_iff Z hw dc params u cc).mp bc
  apply ne
  apply Z.1.eq_of_same_members
  intro v
  constructor
  · intro vb
    obtain ⟨r,vr⟩ := constant_value_exists (F:=F) Z hw dc params u cc ((ow.mem bw).mem vb)
    exact (fix vb vr).symm ▸ constant_value_mem Z hw dc params u cc vb vr bc
  · intro vt
    obtain ⟨q,qf,qv⟩ := (e.full _ _).mp (ft.symm ▸ vt)
    revert qf qv
    refine Quotient.inductionOn q (fun g gf gv => ?_)
    have good : Large I U fun i => M.mem (val g i) b :=
      large_mono ((read_mem Z u.1 g f).mp gf) (fun i h => (fr i) ▸ h)
    obtain ⟨d,dw,agree⟩ := nat_constant Z hw u cc g (large_mono good (fun _ h => ow.transitive b bw _ h))
    have db := (large_constant u (M.mem d b)).mp (large_mono (large_and u.1 good agree) (fun _ h => h.2 ▸ h.1))
    obtain ⟨s,sr⟩ := constant_ordinal (I:=I) (F:=F) Z (ow.mem dw)
    have same : germ u.1 g=germ u.1 s := Quotient.sound (large_mono agree fun i eq => eq.trans (sr i).symm)
    have dval : ConstantValue I U F d v := (constant_value_iff Z hw dc params u cc).mpr ⟨s,sr,(congrArg e.map same).symm.trans gv⟩
    exact (fix db dval) ▸ db

include Z hw dc params u cc in
theorem constant_value_omega {y : M.Domain} (cv : ConstantValue I U F w y) : w=y := by
  obtain ⟨f,fr,ft⟩ := (constant_value_iff Z hw dc params u cc).mp cv
  obtain ⟨b,br,members⟩ := omega_members (F:=F) Z hw u cc
  have both : germ u.1 f=germ u.1 b := Quotient.sound ⟨I,u.1.2.1,fun i _ => (fr i).trans (br i).symm⟩
  have by₀ : e.map (germ u.1 b)=y := (congrArg e.map both).symm.trans ft
  apply Z.1.eq_of_same_members
  intro n
  constructor
  · intro nw
    obtain ⟨r,v⟩ := constant_value_exists (F:=F) Z hw dc params u cc ((hw.isOrdinal K).mem nw)
    exact (constant_value_nat Z hw dc params u cc nw v).symm ▸ constant_value_mem Z hw dc params u cc nw v cv
  · intro ny
    obtain ⟨q,qb,qn⟩ := (e.full _ _).mp (by₀.symm ▸ ny)
    obtain ⟨m,mw,s,sr,rfl⟩ := (members q).mp qb
    exact (constant_value_nat Z hw dc params u cc mw ((constant_value_iff Z hw dc params u cc).mpr ⟨s,sr,qn⟩)) ▸ mw

#print axioms constant_value_nat
#print axioms constant_value_omega
end UltimateL.Intro.RankMarker.WoodinProduct.Hod
