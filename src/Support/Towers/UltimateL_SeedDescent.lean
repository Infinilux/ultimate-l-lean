import UltimateL_SeedTable
import UltimateL_PrelimChartTransfer

/-!
# A bounded obstruction to well-foundedness of tower quotients

A nonempty part of a quotient with no minimal element can be pulled
back to a set of representative graphs. Every comparison is then read
from the ground table. The resulting statement is Δ₀ with just four
parameters, so that it can be reflected to the local tower.
-/
namespace UltimateL.Seed
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Prelim UltimateL.CollapseTrace
universe u v w
variable {M : Structure.{u}} {N : Structure.{v}} {D : Structure.{w}}

set_predicate Descent / descent_m (X H T S) in M satisfies descent_sat_l :=
  ⟪(∃ r ∈ S, r ∈ X) ∧
    ∀ r ∈ S, r ∈ X ∧ (∃ p ∈ H, fn0_sat_l(p,X,r)) ∧
      ∃ s ∈ S, selected_sat(H,T,s,r)⟫

noncomputable def descentCode : Formula 1 4 := descent_m (.bound 0) (.bound 1) (.bound 2) (.bound 3)

theorem descent_closed : descentCode.FreeClosed :=
  descent_m_freeClosed _ _ _ _ rfl rfl rfl rfl

theorem descent_delta : descentCode.IsDelta0 :=
  .conj (.existsMem _ (.mem _ _)) (.forallMem _ (.conj (.mem _ _)
    (.conj (.existsMem _ (fn0_delta_l ..)) (.existsMem _ (selected_delta ..)))))

def descentEnv (M : Structure) (v : Fin 4 → M.Domain) : Env M 4 := ⟨v,fun _ => v 0⟩

theorem descentCode_sat (ex : Extensional M) (v : Fin 4 → M.Domain) :
    Formula.satisfies (descentEnv M v) descentCode ↔ Descent (v 0) (v 1) (v 2) (v 3) :=
  descent_sat_l ex (descentEnv M v) (.bound 0) (.bound 1) (.bound 2) (.bound 3)

section
variable {P R X T Y Q : M.Domain} {G : M.Domain → Prop} (Z : M.Models ZF)
    (gen : Generic_d M P R P G)
    {e : M.Domain → N.Domain} (en : N.Models ZF) (inj : Function.Injective e)
    (full : ∀ x y, N.mem y (e x) ↔ ∃ z, M.mem z x ∧ e z = y)
    {H A q C L : N.Domain} (hH : ∀ y, N.mem y H ↔ ∃ b, G b ∧ e b = y)
    (table : Fe_table_d false X P X Y Q T)
local notation "I" => kp_pair_l (ZF.modelsKP Z)
include gen en inj full hH table

theorem descent_of_failure (quot : Fe_quotient_d Z (G := G) e X A q C L)
    (bad : ¬ Wf_rel_d C L) : ∃ S, Descent (e X) H (e T) S := by
  unfold Wf_rel_d at bad
  simp only [Classical.not_forall,not_exists] at bad
  obtain ⟨B,sub,⟨a,ha⟩,step⟩ := bad
  obtainₛ S,hs := ⟪r ∈ A | ∃ t ∈ B, rd_entry0_sat_l(r,t,q)⟫
  obtain ⟨f,fa⟩ := (quot.range a).mp (sub a ha)
  obtain ⟨r,br,rfl⟩ := (quot.representatives f).mp (quot.function.bound_l fa).1
  refine ⟨S,⟨_,(hs _).mpr ⟨(quot.function.bound_l fa).1,_,ha,fa⟩,
    (image_member_l e inj full).mpr br.1⟩,?_⟩
  intro g hg
  obtain ⟨ga,b,hb,gb⟩ := (hs g).mp hg
  obtain ⟨s,bs,rfl⟩ := (quot.representatives g).mp ga
  have pred : ∃ d, N.mem d B ∧ Rd_entry_d d b L := by
    apply Classical.byContradiction
    exact fun h => step b ⟨hb,fun d hd db => h ⟨d,hd,db⟩⟩
  obtain ⟨d,hd,db⟩ := pred
  obtain ⟨t,td⟩ := (quot.range d).mp (sub d hd)
  obtain ⟨u,bu,rfl⟩ := (quot.representatives t).mp (quot.function.bound_l td).1
  refine ⟨(image_member_l e inj full).mpr bs.1,⟨e s.condition,(hH _).mpr ⟨_,s.generic,rfl⟩,
    (fe_fn_image_l Z.1 en.1 e inj full _ _ _).mp bs.2⟩,
    _,(hs _).mpr ⟨(quot.function.bound_l td).1,_,hd,td⟩,?_⟩
  exact (fe_selected_atom_l Z en.1 e inj full hH table (fun p hp => (gen.proper p hp).1)
    bu.1 bs.1 bu.2 bs.2).mpr ((quot.membership u s d b bu bs td gb).mp db)

end

section
variable {P R X T : M.Domain} {G : M.Domain → Prop} (Z : M.Models ZF)
    (order : OrderGraph M P R) (gen : Generic_d M P R P G)
    {e : M.Domain → N.Domain} (en : N.Models ZF) (inj : Function.Injective e)
    (full : ∀ x y, N.mem y (e x) ↔ ∃ z, M.mem z x ∧ e z = y)
    {H : N.Domain} (hH : ∀ y, N.mem y H ↔ ∃ b, G b ∧ e b = y)
local notation "I" => kp_pair_l (ZF.modelsKP Z)
local notation "F" => ft_structure_l Z order gen

include en inj full hH in
/-- No surjectivity or choice of code for elements of a rank is needed:
the forward factor map already rules out the obstruction. -/
theorem no_descent (selects : ∀ s r : Ft_rep_m I G, Fe_bounded_d Z X s →
    Fe_bounded_d Z X r → (Fe_selected_d H (e T) (e s.graph) (e r.graph) ↔ Ft_mem_d I s r))
    {j : (F).Domain → D.Domain} (pe : Pe_d (M:=F) (N:=D) j)
    (wf : WellFounded D.mem) {S : N.Domain} (bad : Descent (e X) H (e T) S) : False := by
  obtain ⟨A,allowed⟩ := fe_allowed_exists_l (E := N) en (e X) (e X) H
  have rep (a : N.Domain) (ha : N.mem a S) :
      ∃ r : Ft_rep_m I G, Fe_bounded_d Z X r ∧ e r.graph = a := by
    obtain ⟨ax,fn,_⟩ := bad.2 a ha
    obtain ⟨r,hr,fr,er⟩ := fe_allowed_rep_l Z en.1 e inj full hH allowed
      ((allowed a).mpr ⟨ax,fn⟩)
    exact ⟨r,⟨hr,fr⟩,er⟩
  let val := fun r => j (ft_class_l Z order gen r)
  have none (x : D.Domain) : ∀ r : Ft_rep_m I G, Fe_bounded_d Z X r →
      N.mem (e r.graph) S → val r = x → False := by
    induction x using wf.induction with
    | h x ih =>
      intro r br sr eq
      obtain ⟨s,hs,step⟩ := (bad.2 _ sr).2.2
      obtain ⟨t,bt,rfl⟩ := rep s hs
      have desc : D.mem (val t) (val r) := (mem_iff pe _ _).mp
        ((ft_class_member_l Z order gen t r).mpr ((selects t r bt br).mp step))
      exact ih (val t) (eq ▸ desc) t bt hs rfl
  obtain ⟨a,ha,_⟩ := bad.1
  obtain ⟨r,br,rfl⟩ := rep a ha
  exact none _ r br ha rfl
end

end UltimateL.Seed
