import UltimateL_WoodinSTBoundedPast

/-! No collection of all branches is a parameter of the bounded
test. Competing branches are individual functions belonging to H.
Finite optimality has exactly the meaning of the existing selector. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


set_predicate GhSTCompare / ghSTCompare_m (w p x t y u j) in M using Z, Z.1 :=
  ⟪GhSTPast(w,p,x,t,y,u,j) → ∀ b ∈ w, ∀ a ∈ p, ∀ d ∈ w, ∀ c ∈ p,
    GhSTLetter(x,t,j,b,a) → GhSTLetter(y,u,j,d,c) →
      (∀ i ∈ b, i ∈ d) ∧ (Formula.satisfies_extensionalEq_iff_eq(b,d) → ∀ i ∈ a, i ∈ c)⟫

theorem gh_st_compare_delta {n} (w p x t y u j : Term n) : (ghSTCompare_m w p x t y u j).IsDelta0 :=
  .imp (gh_st_past_delta ..) (.forallMem _ (.forallMem _ (.forallMem _ (.forallMem _
    (.imp (gh_st_letter_delta ..) (.imp (gh_st_letter_delta ..)
      (.conj (.forallMem _ (.mem ..)) (.imp (.atom _ _ _) (.forallMem _ (.mem ..))))))))))

set_predicate GhSTBest / ghSTBest_m (H w p Q T l c n x t) in M using Z :=
  ⟪GhSTFixedPath(w,p,Q,T,l,c,x,t) ∧ ∀ j ∈ n, ∀ y ∈ H, ∀ u ∈ H,
    GhSTFixedPath(w,p,Q,T,l,c,y,u) → GhSTCompare(w,p,x,t,y,u,j)⟫

theorem gh_st_best_delta {d} (H w p Q T l c n x t : Term d) :
    (ghSTBest_m H w p Q T l c n x t).IsDelta0 :=
  .conj (gh_st_fixed_path_delta ..) (.forallMem _ (.forallMem _ (.forallMem _
    (.imp (gh_st_fixed_path_delta ..) (gh_st_compare_delta ..)))))

variable {H w p Q T l c I W n x t : M.Domain}
    (hw : M.IsOmega w) (lf : M.IsSetFunctionFromTo J l w w)
    (cf : M.IsSetFunctionFromTo J c w w)
    (idn : ∀ i a, Rd_entry_d i a I ↔ M.mem i w ∧ i=a)
    (xr : ∀ y, Fn0_d w w y → M.mem y H) (tr : ∀ u, Fn0_d w p u → M.mem u H)
    (fiber : ∀ y u, Rd_entry_d y u W ↔ GhTreeFiber Z w p Q T l c y u)

include hw lf cf idn xr tr fiber in
set_option maxHeartbeats 1500000 in
theorem gh_st_best :
    GhSTBest (M:=M) H w p Q T l c n x t ↔ GhOptimal (M:=M) W I I n x t := by
  have row y u := (fiber y u).trans (gh_st_fixed_path Z hw lf cf).symm
  constructor
  · rintro ⟨one,good⟩
    refine ⟨(row x t).mpr one,?_⟩
    intro j jn y u yu past b a d k left right
    have two := (row y u).mp yu
    have xf := one.1.1
    have tf := one.1.2.1
    have yf := two.1.1
    have uf := two.1.2.1
    have ba := (gh_st_letter idn xf).mpr left
    have dk := (gh_st_letter idn yf).mpr right
    exact good j jn y (xr _ yf) u (tr _ uf) two ((gh_st_past idn xf tf yf uf).mpr past)
      b (xf.bound_l ba.1).2 a (tf.bound_l ba.2).2 d (yf.bound_l dk.1).2 k (uf.bound_l dk.2).2 ba dk
  rintro ⟨xt,good⟩
  have one := (row x t).mp xt
  refine ⟨one,?_⟩
  intro j jn y _ u _ two past b _ a _ d _ k _ ba dk
  exact good j jn y u ((row y u).mpr two)
    ((gh_st_past idn one.1.1 one.1.2.1 two.1.1 two.1.2.1).mp past)
    b a d k ((gh_st_letter idn one.1.1).mp ba) ((gh_st_letter idn two.1.1).mp dk)

#print axioms gh_st_best_delta
#print axioms gh_st_best
end UltimateL.Intro.RankMarker
