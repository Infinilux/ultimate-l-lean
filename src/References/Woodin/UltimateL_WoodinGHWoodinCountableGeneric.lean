import YesMetaZFC.Model.Forcing.Extension.Generic
import YesMetaZFC.Model.Forcing.Extension.Isomorphism

/-! External countability for the project models is enough to choose a
post-factor collapse generic, even when the collapse cardinal is not
internally countable in the original model. No external well-foundedness
or existence of the generic as an object of the old model is asserted. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}

theorem gh_woodin_countable_of_injection (e : N.Domain → M.Domain)
    (inj : Function.Injective e)
    (count : ∃ enumerate : Nat → M.Domain, Function.Surjective enumerate) :
    ∃ enumerate : Nat → N.Domain, Function.Surjective enumerate := by
  classical
  obtain ⟨enumerate,onto⟩ := count
  let a := Classical.choice N.nonempty
  let f (n : Nat) : N.Domain :=
    if h : ∃ x, e x = enumerate n then Classical.choose h else a
  refine ⟨f,fun x => ?_⟩
  obtain ⟨n,nx⟩ := onto (e x)
  have h : ∃ y, e y = enumerate n := ⟨x,nx.symm⟩
  refine ⟨n,inj ?_⟩
  have eq : e (f n) = enumerate n := by
    unfold f
    rw [dite_eq_left h]
    exact Classical.choose_spec h
  exact eq.trans nx

theorem gh_woodin_countable_quotient (Z : M.Models ZF) {P O b : M.Domain}
    {G : M.Domain → Prop}
    (count : ∃ enumerate : Nat → M.Domain, Function.Surjective enumerate) :
    ∃ enumerate : Nat → (extension_l M Z P O b G).Domain, Function.Surjective enumerate := by
  classical
  let E := extension_l M Z P O b G
  obtain ⟨enumerate,onto⟩ := count
  let a := Classical.choice E.nonempty
  let f (n : Nat) : E.Domain :=
    if h : Name_d M P (enumerate n) then
      Classical.choose (name_value_l (R:=O) (z:=b) (U:=G) h)
    else a
  refine ⟨f,fun x => ?_⟩
  obtain ⟨t,ht,tx⟩ := value_name_l (M:=M) (B:=P) (R:=O) (z:=b) (U:=G) x
  obtain ⟨n,nx⟩ := onto t
  have h : Name_d M P (enumerate n) := nx.symm ▸ ht
  refine ⟨n,?_⟩
  have read : Qval_d M P O b G (enumerate n) (f n) := by
    unfold f
    rw [dite_eq_left h]
    exact Classical.choose_spec (name_value_l (R:=O) (z:=b) (U:=G) h)
  -- The syntactic class chosen is the class of this very same name.
  exact qval_unique_l (nx ▸ read) tx

theorem gh_woodin_generic_of_countable {P O b a : M.Domain}
    (ord : Cond_order_d M P O b)
    (count : ∃ enumerate : Nat → M.Domain, Function.Surjective enumerate)
    (ap : M.mem a P) (an : a ≠ b) :
    ∃ G, Generic_d M P O b G ∧ G a := by
  obtain ⟨f,onto⟩ := count
  exact internal_generic_l ord f onto ap an

#print axioms gh_woodin_countable_of_injection
#print axioms gh_woodin_countable_quotient
#print axioms gh_woodin_generic_of_countable
end UltimateL.Intro.RankMarker
