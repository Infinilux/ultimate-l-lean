import UltimateL_WoodinGHTreeFiber

/-! Canonical selection of a point in any nonempty real section of
a Suslin projection, by simultaneous minimization of both coordinates. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded
variable {w R X Y D U A B C L P Q G H T W N F S f g a b c n i j r x y z η θ : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
variable {I p v t u l h : M.Domain}
    (hw : M.IsOmega w) (op : M.IsOrdinal p)
    (pair : M.IsCartesianProduct J Q w p) (space : Fseq_space_d J w Q H)
    (split : GhDigits Z w l h)

set_predicate GhFiberPick / ghFiberPick_m (w p Q T l I N c x) in M using Z, J, Z.1 :=
  ⟪(∃ t, GhTreeFiber(w,p,Q,T,l,c,x,t)) ∧ ∃ W, Formula.satisfies_isRelation_iff(W) ∧
    (∀ y u, rd_entry0_sat_l(y,u,W) ↔ GhTreeFiber(w,p,Q,T,l,c,y,u)) ∧ GhFirstLimit(w,W,I,N,x)⟫

include Z in
theorem gh_fiber_unique (a : GhFiberPick Z w p Q T l I N c x)
    (b : GhFiberPick Z w p Q T l I N c y) : x = y := by
  obtain ⟨⟨_,f,_⟩,W,rel,read,first⟩ := a
  obtain ⟨⟨_,g,_⟩,V,rel',read',last⟩ := b
  obtain rfl := rel.eq_of_pairMember_iff Z.1 rel' fun s t => (read s t).trans (read' s t).symm
  exact gh_first_limit_unique Z f.1 g.1 first last

include real op in
set_option maxHeartbeats 1400000 in
theorem gh_fiber_pick (lf : M.IsSetFunctionFromTo J l w w) (cr : M.mem c R)
    (idn : ∀ i, M.mem i w → Rd_entry_d i i I)
    (single : ∀ i a b, Rd_entry_d i a I → Rd_entry_d i b I → a = b)
    (inj : M.IsSetInjectionFromTo J N w w) (ne : ∃ y u, GhTreeFiber Z w p Q T l c y u) :
    ∃ x, GhFiberPick Z w p Q T l I N c x := by
  obtain ⟨B,bs⟩ := ZF.exists_functionSpace Z J w p
  obtainₛ C,un := ⟪R ∪ B⟫
  obtainₛ W,rel,h := ⟪y,u ∈ C | GhTreeFiber(w,p,Q,T,l,c,y,u)⟫ using J
  have read y u : Rd_entry_d y u W ↔ GhTreeFiber Z w p Q T l c y u := by
    refine (h y u).trans ⟨fun t => t.2.2,fun t => ⟨?_,?_,t⟩⟩
    · exact (un y).mpr (.inl ((real.2 y).mpr (fn0_function_l K t.1.1)))
    · exact (un u).mpr (.inr ((bs u).mpr (fn0_function_l K t.1.2.1)))
  have ok y u (e : Rd_entry_d y u W) : Fn0_d w w y ∧ Fn0_d w p u :=
    let t := (read y u).mp e
    ⟨t.1.1,t.1.2.1⟩
  obtain ⟨y,u,good⟩ := ne
  obtain ⟨x,t,xf,tf,first,near⟩ := gh_pair_limit Z real.1 idn single (real.1.isOrdinal K)
    op inj ok ⟨y,u,(read y u).mpr good⟩
  refine ⟨x,⟨t,gh_fiber_closed Z real lf cr xf tf ?_⟩,W,rel.1,read,first⟩
  intro n nw
  obtain ⟨v,a,e,g⟩ := near n nw
  exact ⟨v,a,(read v a).mp e,g⟩

#print axioms gh_fiber_unique
#print axioms gh_fiber_pick
end UltimateL.Intro.RankMarker
