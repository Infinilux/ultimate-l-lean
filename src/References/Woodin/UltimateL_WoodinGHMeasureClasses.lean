import UltimateL_WoodinGHWeakPartition

/-! A complete ultrafilter sees either a constant class or many
different classes in a bounded initial segment of a total comparison.
This uses completeness in the model where the relations are sets. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {κ θ U S E T μ B f : M.Domain} (ord : M.IsOrdinal κ)
    (ultra : Maximal_d (ℳ := M) κ U) (cc : Ed_complete_d κ κ U)

def GhSmallRows (κ U E : M.Domain) : Prop :=
  ∀ i, M.mem i κ → ∀ V, M.mem V U → ¬ (∀ x, M.mem x V → Rd_entry_d i x E)

include Z ultra cc in
theorem gh_avoid_rows (su : M.mem S U) (small : GhSmallRows (M := M) κ U E)
    (mk : M.mem μ κ) (bk : M.MemberSubset B κ) (fn : Fn0_d μ B f) :
    ∃ x, M.mem x S ∧ ∀ j i, Rd_entry_d j i f → ¬ Rd_entry_d i x E := by
  obtainₛ P,pow := ⟪𝒫(κ)⟫
  obtainₛ (point) g,gf,read := ⟪j ∈ μ ↦ V ∈ U | ∃ i, rd_entry0_sat_l(j,i,f) ∧
    ∀ x, x ∈ V ↔ x ∈ κ ∧ ¬ rd_entry0_sat_l(i,x,E)⟫ using J
  case value =>
    intro j jm
    obtain ⟨i,ib,ji⟩ := fn.2.1 j jm
    obtainₛ A,a := ⟪x ∈ κ | rd_entry0_sat_l(i,x,E)⟫
    obtainₛ V,v := ⟪x ∈ κ | ¬ x ∈ A⟫
    have vu := (maximal_decides_d K pow ultra (show M.MemberSubset A κ from
      fun x xa => ((a x).mp xa).1) v).resolve_left (fun au =>
        small i (bk i ib) A au (fun x xa => ((a x).mp xa).2))
    have law x := (v x).trans (and_congr_right fun xk =>
      not_congr ((a x).trans (and_iff_right xk)))
    refine ⟨V,vu,⟨i,ji,law⟩,?_⟩
    rintro V' ⟨i',ji',law'⟩
    obtain rfl := (fn0_function_l K fn).1.2 _ _ _ ji ji'
    exact Z.1.eq_of_same_members _ _ fun x => (law x).trans (law' x).symm
  obtain ⟨A,au,h⟩ := cc μ mk g (fn0_of_function_l K gf)
  obtain ⟨D,du,ds,da⟩ := ultra.1.2.2.2 S A su au
  obtain ⟨x,xd⟩ := ultra.2.1 D du
  refine ⟨x,ds x xd,?_⟩
  intro j i ji
  have jm := (fn.bound_l ji).1
  obtain ⟨V,vu,jv⟩ := gf.2.2 j jm
  obtain ⟨_,i',ji',law⟩ := (read j V).mp jv
  obtain rfl := (fn0_function_l K fn).1.2 _ _ _ ji ji'
  exact ((law x).mp (((h x).mp (da x xd)).2 j jm V vu jv)).2

include Z ord ultra cc in
theorem gh_many_classes (su : M.mem S U) (small : GhSmallRows (M := M) κ U E)
    (eqv : ∀ i, M.mem i κ → Rd_entry_d i i E)
    (sym : ∀ i j, M.mem i κ → M.mem j κ → Rd_entry_d i j E → Rd_entry_d j i E)
    (trans : ∀ i j k, M.mem i κ → M.mem j κ → M.mem k κ →
      Rd_entry_d i j E → Rd_entry_d j k E → Rd_entry_d i k E)
    (tk : M.mem θ κ) :
    ∃ g, Fn0_d θ S g ∧ ∀ j k i l, Rd_entry_d j i g → Rd_entry_d k l g →
      Rd_entry_d i l E → j = k := by
  have sk := ultra.1.1 S su
  obtainₛ D,d := ⟪x ∈ S | ∀ y ∈ x, y ∈ S → ¬ rd_entry0_sat_l(y,x,E)⟫
  have ds : M.MemberSubset D S := fun x xd => ((d x).mp xd).1
  have dk : M.MemberSubset D κ := fun x xd => sk x (ds x xd)
  obtain ⟨_,δ,_,wo,tp⟩ := ZF.exists_membershipWellOrderType_of_subsetOrdinal Z J ord dk
  obtain ⟨f,bij⟩ := (tp.equinumerous Z J wo).symm Z J
  have ff := fn0_of_function_l K bij.1.1
  have high : ¬ M.mem δ κ := by
    intro low
    obtain ⟨x,xs,no⟩ := gh_avoid_rows Z ultra cc su small low dk ff
    obtainₛ A,a := ⟪y ∈ S | rd_entry0_sat_l(y,x,E)⟫
    obtain ⟨i,ia,min⟩ := KP.mem_minimal_exists_d K ⟨x,(a x).mpr ⟨xs,eqv x (sk x xs)⟩⟩
    obtain ⟨is',ix⟩ := (a i).mp ia
    have id : M.mem i D := (d i).mpr ⟨is',fun y yi ys yj =>
      min y ((a y).mpr ⟨ys,trans y i x (sk y ys) (sk i is') (sk x xs) yj ix⟩) yi⟩
    obtain ⟨j,_,ji⟩ := bij.2 i id
    exact no j i ji ix
  have sub : M.MemberSubset θ δ := by
    rcases KP.ordinal_trichotomy_l K (tp.isOrdinal Z J wo) ord with eq|lt|gt
    · exact eq.symm ▸ ord.transitive θ tk
    · exact (high lt).elim
    · exact fun x xt => (tp.isOrdinal Z J wo).transitive κ gt x (ord.transitive θ tk x xt)
  obtainₛ (point) g,gf,read := ⟪j ∈ θ ↦ i ∈ S | rd_entry0_sat_l(j,i,f)⟫ using J
  case value =>
    intro j jt
    obtain ⟨i,id,ji⟩ := ff.2.1 j (sub j jt)
    exact ⟨i,ds i id,ji,fun l jl => bij.1.1.1.2 _ _ _ ji jl⟩
  refine ⟨g,fn0_of_function_l K gf,?_⟩
  intro j k i l ji kl il
  have a := ((read j i).mp ji).2
  have b := ((read k l).mp kl).2
  have id := (ff.bound_l a).2
  have ld := (ff.bound_l b).2
  rcases ord.compare_eq_l Z.1 (dk i id) (dk l ld) with rfl|p|p
  · exact bij.1.2 _ _ _ a b
  · exact (((d l).mp ld).2 i p (ds i id) il).elim
  · exact (((d i).mp id).2 l p (ds l ld) (sym i l (dk i id) (dk l ld) il)).elim


/- For any total comparison T there is a single bound for
θ pairwise inequivalent points, provided no E-class is large.
Rows of T are the lower cones. -/
include Z ord ultra cc in
theorem gh_bounded_classes (small : GhSmallRows (M := M) κ U E)
    (eqv : ∀ i, M.mem i κ → Rd_entry_d i i E)
    (sym : ∀ i j, M.mem i κ → M.mem j κ → Rd_entry_d i j E → Rd_entry_d j i E)
    (trans : ∀ i j k, M.mem i κ → M.mem j κ → M.mem k κ →
      Rd_entry_d i j E → Rd_entry_d j k E → Rd_entry_d i k E)
    (total : ∀ i j, M.mem i κ → M.mem j κ → Rd_entry_d i j T ∨ Rd_entry_d j i T)
    (tk : M.mem θ κ) :
    ∃ x, M.mem x κ ∧ ∃ g, Fn0_d θ κ g ∧
      (∀ j i, Rd_entry_d j i g → Rd_entry_d x i T) ∧
      ∀ j k i l, Rd_entry_d j i g → Rd_entry_d k l g → Rd_entry_d i l E → j = k := by
  by_cases low : GhSmallRows (M := M) κ U T
  · obtain ⟨g,gf,inj⟩ := gh_many_classes Z ord ultra cc ultra.1.2.1 small eqv sym trans tk
    obtain ⟨x,xk,h⟩ := gh_avoid_rows Z ultra cc ultra.1.2.1 low tk (fun _ a => a) gf
    exact ⟨x,xk,g,gf,fun j i ji => (total x i xk (gf.bound_l ji).2).resolve_right (h j i ji),inj⟩
  apply Classical.byContradiction
  intro no
  apply low
  intro x xk S su bound
  obtain ⟨g,gf,inj⟩ := gh_many_classes Z ord ultra cc su small eqv sym trans tk
  refine no ⟨x,xk,g,?_,fun j i ji => bound i (gf.bound_l ji).2,inj⟩
  have sk := ultra.1.1 S su
  refine ⟨?_,?_,fun j _ i _ l _ => (fn0_function_l K gf).1.2 j i l⟩
  · intro p pg
    obtain ⟨j,jt,i,is',pair⟩ := gf.1 p pg
    exact ⟨j,jt,i,sk i is',pair⟩
  · intro j jt
    obtain ⟨i,is',ji⟩ := gf.2.1 j jt
    exact ⟨i,sk i is',ji⟩

#print axioms gh_avoid_rows
#print axioms gh_many_classes
#print axioms gh_bounded_classes
end UltimateL.Intro.RankMarker
