import UltimateL_SteelTrace

/-! Approximation of new functions modulo a complete ultrafilter.
Only one condition is needed on a set of measure one. -/
namespace UltimateL.Sealing.Measure
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {P U : M.Domain} {J : M.Domain → Prop}
    (ord : Cond_order_d M P U P) (g : Generic_d M P U P J)
local_alias "E" => extension_l M Z P U P J
local_alias "ZE" => preserves_zf_l ord Z g
variable (e : FullMap M E) (ground : ∀ x, Gval_d M P U P J x (e.map x))

set_predicate Slice / slice_m (F p x y) in M :=
  ⟪∃ z t, kpair0_sat_l(z,x,y) ∧ rd_entry0_sat_l(z,t,F) ∧ p ∈ t⟫

include ord g ground in
/-- The agreement set itself may be chosen old. This works for every
checked target, not just functions with values in the ordinals. -/
theorem old_function {X Y : M.Domain} {ν f : E.Domain}
    (ultra : FilterZF.Maximal_d (ℳ := E) (e.map X) ν)
    (closed : CompleteOn (M := E) (e.map P) ν)
    (fn : Fn0_d (M := E) (e.map X) (e.map Y) f) :
    ∃ h A, Fn0_d (M := M) X Y h ∧ M.MemberSubset A X ∧ E.mem (e.map A) ν ∧
      ∀ x, M.mem x A → ∀ y, Rd_entry_d (M := M) x y h →
        Rd_entry_d (M := E) (e.map x) (e.map y) f := by
  obtain ⟨S,prod⟩ := ZF.exists_cartesianProduct Z I X Y
  obtain ⟨T,pow⟩ := ZF.exists_powerSet Z P
  obtain ⟨F,ff,read⟩ := truth_table Z ord g e ground pow S f
  have sound p (gp : J p) x y (s : Slice (M := M) F p x y) :
      Rd_entry_d (M := E) (e.map x) (e.map y) f := by
    obtain ⟨z,t,k,zt,pt⟩ := s
    exact ⟨e.map z,image_kpair_l e.map e.full k,(read z t zt).mpr ⟨p,gp,pt⟩⟩
  obtain ⟨Q,q⟩ := ZF.exists_powerSet Z X
  obtainₛ (point) H,hH,rows := ⟪p ∈ P ↦ A ∈ Q | ∀ x, x ∈ A ↔ x ∈ X ∧
    ∃ y ∈ Y, Slice(F,p,x,y)⟫ using I
  case value =>
    intro p _
    obtainₛ A,ha := ⟪x ∈ X | ∃ y ∈ Y, Slice(F,p,x,y)⟫
    exact ⟨A,(q A).mpr (fun x hx => ((ha x).mp hx).1),ha,
      fun B hb => Z.1.eq_of_same_members _ _ (fun x => (ha x).trans (hb x).symm)⟩
  have eh := (fe_fn_image_l Z.1 ZE.1 e.map e.inj e.full P Q H).mp
    (fn0_of_function_l (ZF.modelsKP Z) hH)
  obtain ⟨v,hv,point⟩ := simultaneous ZE ultra closed eh (by
    intro B hb
    obtain ⟨b,bb,rfl⟩ := (e.full Q B).mp hb
    exact mapped_sub e ((q b).mp bb))
  obtain ⟨x,hx,rfl⟩ := (e.full X v).mp hv
  obtain ⟨w,hw,xw⟩ := fn.2.1 _ (e.mem.mpr hx)
  obtain ⟨d,hd,rfl⟩ := (e.full Y w).mp hw
  obtain ⟨z,k⟩ := I.total x d
  obtain ⟨t,_,zt⟩ := ff.2.1 z ((prod z).mpr ⟨x,hx,d,hd,k⟩)
  obtain ⟨a,ka,ha⟩ := xw
  have eq := kpair_unique_l E ZE.1 (image_kpair_l (N := E) e.map e.full k) ka
  obtain ⟨p,gp,pt⟩ := (read z t zt).mp (eq.symm ▸ ha)
  obtain ⟨A,hA,pa⟩ := hH.2.2 p (g.proper p gp).1
  have row := ((rows p A).mp pa).2
  have large := (point _ _ (mapped_edge e pa)).mp
    (e.mem.mpr ((row x).mpr ⟨hx,d,hd,z,t,k,zt,pt⟩))
  obtainₛ (point) h,fh,law := ⟪u ∈ X ↦ y ∈ Y | (u ∈ A ∧ Slice(F,p,u,y)) ∨
    (u ∉ A ∧ y = d)⟫ using I
  case value =>
    intro u _
    by_cases yes : M.mem u A
    · obtain ⟨y,hy,sy⟩ := ((row u).mp yes).2
      refine ⟨y,hy,Or.inl ⟨yes,sy⟩,fun y' other => ?_⟩
      obtain ⟨_,sy'⟩ := other.resolve_right (fun n => n.1 yes)
      exact e.inj ((fn0_function_l (ZF.modelsKP ZE) fn).1.2 _ _ _
        (sound p gp u y sy) (sound p gp u y' sy'))
    · exact ⟨d,hd,Or.inr ⟨yes,rfl⟩,fun y' other =>
        ((other.resolve_left (fun b => yes b.1)).2).symm⟩
  refine ⟨h,A,fn0_of_function_l (ZF.modelsKP Z) fh,(q A).mp hA,large,fun u hu y uy => ?_⟩
  exact sound p gp u y ((((law u y).mp uy).2.resolve_right (fun n => n.1 hu))).2

end UltimateL.Sealing.Measure
