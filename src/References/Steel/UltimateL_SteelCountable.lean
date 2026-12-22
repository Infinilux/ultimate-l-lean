import UltimateL_CountableSealing
import UltimateL_FMW

/-! Recover the set in the countable-tower quotient by separation
from a single positive tree. The other trees can depend on the poset.
No set of reals in the quotient is supplied as part of the test. -/
namespace UltimateL.Sealing
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro
universe u v

section Recovery
variable {N : Structure.{u}} {D : Structure.{v}} (Z : N.Models ZF)
  (i : FullMap N D) {w R Γ : N.Domain} {A : D.Domain}
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- The two sections are tested only at old points, against the external
set. Coverage after forcing is internal to the source model. -/
def LocalTrees (w : N.Domain) (A : D.Domain) : Prop :=
  ∀ P Q, Cond_order_d N P Q P → ∃ H Y F T S,
    N.IsOrdinal H ∧ N.IsCartesianProduct I Y w H ∧ Fseq_space_d I w Y F ∧
    Tree_d (M := N) F T ∧ Tree_d (M := N) F S ∧
    (∀ x, Fn0_d w w x →
      (Tp_projection_d I w w Y F T x ↔ D.mem (i.map x) A) ∧
      (Tp_projection_d I w w Y F S x ↔ ¬ D.mem (i.map x) A)) ∧
    Cr_force_cover_d (M := N) P Q w Y F T S

theorem recover_projection (extD : Extensional D) (real : Baire_d I w R)
    (sub : D.MemberSubset A (i.map R)) (trees : LocalTrees Z i w A) :
    ∃ b, i.map b = A ∧ N.MemberSubset b R ∧ TreeUB Z w b := by
  obtain ⟨e,empty⟩ := KP.exists_empty (ZF.modelsKP Z)
  have ord : Cond_order_d N e e e :=
    ⟨fun p h => (empty p h).elim, fun p _ _ h => (empty p h).elim,
      fun p h => (empty p h).elim⟩
  obtain ⟨_,Y,F,T,_,_,_,_,_,_,pair,_⟩ := trees e e ord
  obtainₛ b,hb := ⟪x ∈ R | tp_projection_sat_l(w,w,Y,F,T,x)⟫ using I
  have read x (hx : N.mem x R) : N.mem x b ↔ D.mem (i.map x) A :=
    (hb x).trans ((and_iff_right hx).trans
      (pair x (fn0_of_function_l (ZF.modelsKP Z) ((real.2 x).mp hx))).1)
  have sb : N.MemberSubset b R := fun x h => ((hb x).mp h).1
  have eq : i.map b = A := by
    have same : ∀ y, D.mem y (i.map b) ↔ D.mem y A := by
        intro y
        constructor
        · intro h
          obtain ⟨x,hx,rfl⟩ := (i.full b _).mp h
          exact (read x (sb x hx)).mp hx
        · intro h
          obtain ⟨x,hx,rfl⟩ := (i.full R _).mp (sub y h)
          exact i.mem.mpr ((read x hx).mpr h)
    exact extD.eq_of_same_members _ _ same
  refine ⟨b,eq,sb,?_⟩
  intro P Q order
  obtain ⟨H,Y',F',T',S',oh,prod,words,t,s,sec,cover⟩ := trees P Q order
  refine ⟨H,Y',F',T',S',oh,prod,words,t,s,?_,cover⟩
  intro x fx
  have law := read x ((real.2 x).mpr (fn0_function_l (ZF.modelsKP Z) fx))
  exact ⟨(sec x fx).1.trans law.symm,(sec x fx).2.trans (not_congr law.symm)⟩

theorem mem_iff_local_trees (extD : Extensional D) (real : Baire_d I w R)
    (good : Gamma Z w R Γ) (sub : D.MemberSubset A (i.map R)) :
    D.mem A (i.map Γ) ↔ LocalTrees Z i w A := by
  constructor
  · intro mem P Q ord
    obtain ⟨b,hb,rfl⟩ := (i.full Γ A).mp mem
    obtain ⟨H,Y,F,T,S,oh,prod,words,t,s,sec,cover⟩ := ((good b).mp hb).2 P Q ord
    exact ⟨H,Y,F,T,S,oh,prod,words,t,s,fun x fx =>
      ⟨(sec x fx).1.trans i.mem.symm,(sec x fx).2.trans (not_congr i.mem.symm)⟩,cover⟩
  · intro trees
    obtain ⟨b,rfl,sb,ub⟩ := recover_projection Z i extD real sub trees
    exact i.mem.mpr ((good b).mpr ⟨sb,ub⟩)
end Recovery

section Countable
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {w δ V P U : M.Domain} {J : M.Domain → Prop}
    (order : ∀ a b, Entry_d M a b U ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
    (g : Generic_d M P U P J)
    (hw : M.IsOmega w) (rank : V_d I δ V) (carrier : Ct_carrier_d I w V P)
    (a : CountablePresentation CM order g)
local_alias "D" => extension_l M Z P U P J
local_alias "CN" => ft_models_zfc_l CM hw rank (Ct_carrier_d.refines_l I carrier) order g
local_alias "ZN" => ZFC.models_zf_l CN

theorem countable_steel_iff_trees {R Γ : M.Domain}
    (real : Baire_d I w R) (good : TopGamma (M := M) w R Γ) :
    SteelInclusion CM order g a (w := w) R Γ ↔
      ∀ A, D.MemberSubset A (a.i.map (a.j R)) →
        UniversalBaire (M := D) (a.i.map (a.j w)) (a.i.map (a.j R)) A →
        LocalTrees ZN a.i (a.j w) A := by
  have el : Elementary a.j := countable_elementary CM order g hw rank carrier a
  have gamma := (topGamma_iff_gamma Z real (theorem32 CM)).mp good
  obtain ⟨rn,gn⟩ := gamma_elementary Z ZN a.j el real gamma
  have extD := (preserves_zf_l (ct_order_l Z carrier order) Z g).1
  exact ⟨fun h A sub ub => (mem_iff_local_trees ZN a.i extD rn gn sub).mp (h A sub ub),
    fun h A sub ub => (mem_iff_local_trees ZN a.i extD rn gn sub).mpr (h A sub ub)⟩
end Countable

#print axioms recover_projection
#print axioms countable_steel_iff_trees
end UltimateL.Sealing
