import UltimateL_WoodinGHBlockOrder

/-! # Concatenating correct assignments and their uniform witnesses -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {ω κ A R P S B a b U e l : M.Domain}
    (prod : M.IsCartesianProduct J P A B)
    (two : ∀ u, M.mem u B ↔ u = e ∨ u = l) (el : M.mem e l)

set_predicate GhBlock / ghBlock_m (c e a) in M :=
  ⟪∀ i x, rd_entry0_sat_l(i,x,a) ↔ ∃ p, kpair0_sat_l(p,i,e) ∧ rd_entry0_sat_l(p,x,c)⟫

include Z in
theorem gh_block_unique {c : M.Domain} (af : Fn0_d A U a) (bf : Fn0_d A U b)
    (one : GhBlock (M := M) c e a) (other : GhBlock (M := M) c e b) : a = b := by
  apply af.ext_l Z.1 bf
  intro i hi
  obtain ⟨x,_,ix⟩ := af.2.1 i hi
  exact ⟨x,ix,(other i x).mpr ((one i x).mp ix)⟩

include prod two el in
theorem gh_join_graph (af : Fn0_d A U a) (bf : Fn0_d A U b) :
    ∃ c, Fn0_d P U c ∧ GhBlock (M := M) c e a ∧ GhBlock (M := M) c l b := by
  have ne : e ≠ l := fun eq => KP.mem_irrefl_d K l (eq ▸ el)
  obtainₛ (point) c,cf,law := ⟪p ∈ P ↦ x ∈ U | ∃ i ∈ A,
    (kpair0_sat_l(p,i,e) ∧ rd_entry0_sat_l(i,x,a)) ∨
    (kpair0_sat_l(p,i,l) ∧ rd_entry0_sat_l(i,x,b))⟫ using J
  case value =>
    intro p hp
    obtain ⟨i,ia,u,ub,pi⟩ := (prod p).mp hp
    rcases (two u).mp ub with rfl | rfl
    · obtain ⟨x,xu,ix⟩ := af.2.1 i ia
      refine ⟨x,xu,⟨i,ia,.inl ⟨pi,ix⟩⟩,?_⟩
      rintro y ⟨j,_,⟨pj,jy⟩ | ⟨pj,_⟩⟩
      · obtain rfl := (J.injective pi pj).1
        exact (fn0_function_l K af).1.2 _ _ _ ix jy
      · exact (ne (J.injective pi pj).2).elim
    · obtain ⟨x,xu,ix⟩ := bf.2.1 i ia
      refine ⟨x,xu,⟨i,ia,.inr ⟨pi,ix⟩⟩,?_⟩
      rintro y ⟨j,_,⟨pj,_⟩ | ⟨pj,jy⟩⟩
      · exact (ne (J.injective pj pi).2).elim
      · obtain rfl := (J.injective pi pj).1
        exact (fn0_function_l K bf).1.2 _ _ _ ix jy
  refine ⟨c,fn0_of_function_l K cf,fun i x => ⟨?_,?_⟩,fun i x => ⟨?_,?_⟩⟩
  · intro ix
    obtain ⟨p,pi⟩ := J.total i e
    have ia := (af.bound_l ix).1
    exact ⟨p,pi,(law p x).mpr ⟨(prod p).mpr ⟨i,ia,e,(two e).mpr (.inl rfl),pi⟩,
      i,ia,.inl ⟨pi,ix⟩⟩⟩
  · rintro ⟨p,pi,px⟩
    obtain ⟨_,j,_,⟨pj,jx⟩ | ⟨pj,_⟩⟩ := (law p x).mp px
    · exact (J.injective pi pj).1.symm ▸ jx
    · exact (ne (J.injective pi pj).2).elim
  · intro ix
    obtain ⟨p,pi⟩ := J.total i l
    have ia := (bf.bound_l ix).1
    exact ⟨p,pi,(law p x).mpr ⟨(prod p).mpr ⟨i,ia,l,(two l).mpr (.inr rfl),pi⟩,
      i,ia,.inr ⟨pi,ix⟩⟩⟩
  · rintro ⟨p,pi,px⟩
    obtain ⟨_,j,_,⟨pj,_⟩ | ⟨pj,jx⟩⟩ := (law p x).mp px
    · exact (ne (J.injective pj pi).2).elim
    · exact (J.injective pi pj).1.symm ▸ jx

set_option maxHeartbeats 750000 in
include prod two el in
theorem gh_join_correct (lex : GhLex Z A R B S) (ok : M.IsOrdinal κ)
    {z C : M.Domain} (left : GhCorrect (M := M) ω κ A R a) (right : GhCorrect (M := M) ω κ A R b)
    (az : GhInside a z) (bz : GhAbove b z) (ac : GhInside a C) (bc : GhInside b C) :
    ∃ c, GhCorrect (M := M) ω κ P S c ∧ GhInside c C ∧ GhBlock c e a ∧ GhBlock c l b := by
  obtain ⟨af,ag,G,F,gs,ff,ar⟩ := left
  obtain ⟨bf,bg,H,V,hs,vf,br⟩ := right
  obtain rfl := Z.1.eq_of_same_members G H fun s => (gs s).trans (hs s).symm
  obtain ⟨c,cf,ca,cb⟩ := gh_join_graph Z prod two el af bf
  obtain ⟨W,wf,wa,wb⟩ := gh_join_graph Z prod two el ff vf
  have le : ¬ M.mem l e := by
    intro h
    obtainₛ U,hu := ⟪{e,l}⟫
    obtain ⟨x,hx,min⟩ := KP.mem_minimal_exists_d K ⟨e,(hu e).mpr (.inl rfl)⟩
    rcases (hu x).mp hx with rfl | rfl
    · exact min l ((hu l).mpr (.inr rfl)) h
    · exact min e ((hu e).mpr (.inl rfl)) el
  refine ⟨c,⟨cf,?_,G,W,gs,wf,?_⟩,?_,ca,cb⟩
  · intro p x px
    obtain ⟨i,ia,u,ub,pi⟩ := (prod p).mp (cf.bound_l px).1
    rcases (two u).mp ub with rfl | rfl
    · obtain ⟨d,dx,below⟩ := ag i x ((ca i x).mpr ⟨p,pi,px⟩)
      refine ⟨d,dx,?_⟩
      intro q y qy qp
      obtain ⟨j,ja,v,vb,qj⟩ := (prod q).mp (cf.bound_l qy).1
      rcases (lex q p j i v _ ja ia vb ub qj pi).mp qp with vu | ⟨rfl,ji⟩
      · rcases (two v).mp vb with rfl | rfl
        · exact (KP.mem_irrefl_d K _ vu).elim
        · exact (le vu).elim
      · exact below j y ((ca j y).mpr ⟨q,qj,qy⟩) ji
    · have ix := (cb i x).mpr ⟨p,pi,px⟩
      obtain ⟨d,dx,below⟩ := bg i x ix
      have zx := bz i x ix
      have ox := ok.mem (cf.bound_l px).2
      have merge : ∃ t, M.mem t x ∧ M.MemberSubset d t ∧ M.MemberSubset z t := by
        rcases ox.compare_eq_l Z.1 dx zx with rfl | dz | zd
        · exact ⟨d,dx,fun _ h => h,fun _ h => h⟩
        · exact ⟨z,zx,(ox.mem zx).transitive.memberSubset dz,fun _ h => h⟩
        · exact ⟨d,dx,fun _ h => h,(ox.mem dx).transitive.memberSubset zd⟩
      obtain ⟨t,tx,dt,zt⟩ := merge
      refine ⟨t,tx,?_⟩
      intro q y qy qp
      obtain ⟨j,ja,v,vb,qj⟩ := (prod q).mp (cf.bound_l qy).1
      rcases (lex q p j i v _ ja ia vb ub qj pi).mp qp with vu | ⟨rfl,ji⟩
      · rcases (two v).mp vb with rfl | rfl
        · exact zt y (az j y ((ca j y).mpr ⟨q,qj,qy⟩))
        · exact (KP.mem_irrefl_d K _ vu).elim
      · exact dt y (below j y ((cb j y).mpr ⟨q,qj,qy⟩) ji)
  · intro p x h px ph
    obtain ⟨i,_,u,ub,pi⟩ := (prod p).mp (cf.bound_l px).1
    rcases (two u).mp ub with rfl | rfl
    · exact ar i x h ((ca i x).mpr ⟨p,pi,px⟩) ((wa i h).mpr ⟨p,pi,ph⟩)
    · exact br i x h ((cb i x).mpr ⟨p,pi,px⟩) ((wb i h).mpr ⟨p,pi,ph⟩)
  · intro p x px
    obtain ⟨i,_,u,ub,pi⟩ := (prod p).mp (cf.bound_l px).1
    rcases (two u).mp ub with rfl | rfl
    · exact ac i x ((ca i x).mpr ⟨p,pi,px⟩)
    · exact bc i x ((cb i x).mpr ⟨p,pi,px⟩)

#print axioms gh_block_unique
#print axioms gh_join_graph
#print axioms gh_join_correct
end UltimateL.Intro.RankMarker
