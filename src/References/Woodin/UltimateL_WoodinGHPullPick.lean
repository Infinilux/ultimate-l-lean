import UltimateL_WoodinGHPullFiber

/-! Least simultaneous limits give canonical outputs on nonempty fibers of a continuously reduced relation. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded Pmax InnerModel.Relative
variable {w R θ P I F E D G U X Y W H κ η A B x y d i j Λ : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)

variable {f g h t u v a b c l k m n r s z V J₀ C L S T N Q o : M.Domain}

variable {p : M.Domain} (op : M.IsOrdinal p)
    (pair : M.IsCartesianProduct J Q w p) (space : Fseq_space_d J w Q H)
    (cont : Map (M := M) w R f)

set_predicate GhPullPick / ghPullPick_m (w p Q T f l I N c x) in M using Z, J, Z.1 :=
  ⟪(∃ t, GhPullFiber(w,p,Q,T,f,l,c,x,t)) ∧ ∃ W, Formula.satisfies_isRelation_iff(W) ∧
    (∀ y u, rd_entry0_sat_l(y,u,W) ↔ GhPullFiber(w,p,Q,T,f,l,c,y,u)) ∧ GhFirstLimit(w,W,I,N,x)⟫

include Z in
theorem gh_pull_unique (a : GhPullPick Z w p Q T f l I N c x)
    (b : GhPullPick Z w p Q T f l I N c y) : x = y := by
  obtain ⟨⟨_,fx,_⟩,W,rel,read,first⟩ := a
  obtain ⟨⟨_,g,_⟩,V,rel',read',last⟩ := b
  obtain rfl := rel.eq_of_pairMember_iff Z.1 rel' fun s t => (read s t).trans (read' s t).symm
  exact gh_first_limit_unique Z fx g first last

include real op cont in
set_option maxHeartbeats 1400000 in
theorem gh_pull_pick (lf : M.IsSetFunctionFromTo J l w w) (cr : M.mem c R)
    (idn : ∀ i, M.mem i w → Rd_entry_d i i I)
    (single : ∀ i a b, Rd_entry_d i a I → Rd_entry_d i b I → a = b)
    (inj : M.IsSetInjectionFromTo J N w w) (ne : ∃ y u, GhPullFiber Z w p Q T f l c y u) :
    ∃ x, GhPullPick Z w p Q T f l I N c x := by
  obtain ⟨B,bs⟩ := ZF.exists_functionSpace Z J w p
  obtainₛ C,un := ⟪R ∪ B⟫
  obtainₛ W,rel,h := ⟪y,u ∈ C | GhPullFiber(w,p,Q,T,f,l,c,y,u)⟫ using J
  have read y u : Rd_entry_d y u W ↔ GhPullFiber Z w p Q T f l c y u := by
    refine (h y u).trans ⟨fun t => t.2.2,fun t => ⟨?_,?_,t⟩⟩
    · exact (un y).mpr (.inl ((real.2 y).mpr (fn0_function_l K t.1)))
    · exact (un u).mpr (.inr ((bs u).mpr (fn0_function_l K t.2.1)))
  have ok y u (e : Rd_entry_d y u W) : Fn0_d w w y ∧ Fn0_d w p u :=
    let t := (read y u).mp e
    ⟨t.1,t.2.1⟩
  obtain ⟨y,u,good⟩ := ne
  obtain ⟨x,t,xf,tf,first,near⟩ := gh_pair_limit Z real.1 idn single (real.1.isOrdinal K)
    op inj ok ⟨y,u,(read y u).mpr good⟩
  refine ⟨x,⟨t,gh_pull_closed Z real cont lf cr xf tf ?_⟩,W,rel.1,read,first⟩
  intro n nw
  obtain ⟨v,a,e,g⟩ := near n nw
  exact ⟨v,a,(read v a).mp e,g⟩

#print axioms gh_pull_unique
#print axioms gh_pull_pick
end UltimateL.Intro.RankMarker
