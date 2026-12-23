import UltimateL_WoodinGHHodExtension

/-! Any complete ultrafilter above Θ makes a family of sets of
reals constant on a measure-one set. No definability restriction
on the family or origin restriction on the ultrafilter. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Intro.Wadge UltimateL.Intro.Remark44.Bounded

set_predicate GhScottRow / ghScottRow_m (R P i X) in M :=
  ⟪∀ x, x ∈ X ↔ x ∈ R ∧ rd_entry0_sat_l(i,x,P)⟫

set_predicate GhRealSame / ghRealSame_m (R P i j) in M :=
  ⟪∀ x ∈ R, rd_entry0_sat_l(i,x,P) ↔ rd_entry0_sat_l(j,x,P)⟫

set_predicate GhRealBelow / ghRealBelow_m (R T P i j) in M using Z, Z.1, J :=
  ⟪∀ X Y, GhScottRow(R,P,i,X) → GhScottRow(R,P,j,Y) → GhRed_d(R,T,Y,X)⟫

def GhConstantRows (R κ U : M.Domain) : Prop :=
  ∀ P, ∃ i, M.mem i κ ∧ ∃ S, M.mem S U ∧ ∀ j, M.mem j S → GhRealSame (M := M) R P i j

variable {ω R κ θ U X Y P i j : M.Domain}

include Z in
theorem gh_scott_row (R P i : M.Domain) :
    ∃ X, GhScottRow (M := M) R P i X := by
  obtainₛ X,h := ⟪x ∈ R | rd_entry0_sat_l(i,x,P)⟫
  exact ⟨X,h⟩

theorem gh_real_same (h : GhScottRow (M := M) R P i X)
    (k : GhScottRow (M := M) R P j X) : GhRealSame (M := M) R P i j := by
  intro x xr
  exact ((h x).trans (and_iff_right xr)).symm.trans ((k x).trans (and_iff_right xr))

include Z in
theorem gh_real_compare {T : M.Domain} (minimum : GhDegreeMinimum Z R T) (P i j : M.Domain) :
    GhRealBelow Z R T P i j ∨ GhRealBelow Z R T P j i := by
  obtain ⟨X,h⟩ := gh_scott_row Z R P i
  obtain ⟨Y,k⟩ := gh_scott_row Z R P j
  have same a B C (u : GhScottRow (M := M) R P a B) (v : GhScottRow (M := M) R P a C) :=
    Z.1.eq_of_same_members _ _ fun t => (u t).trans (v t).symm
  rcases gh_pair_degrees Z minimum (show M.MemberSubset Y R from fun y hy => ((k y).mp hy).1)
    (show M.MemberSubset X R from fun x hx => ((h x).mp hx).1) with l | l
  · left
    intro B C u v
    obtain rfl := same i X B h u
    obtain rfl := same j Y C k v
    exact l
  · right
    intro C B v u
    obtain rfl := same i X B h u
    obtain rfl := same j Y C k v
    exact l

set_option maxHeartbeats 1000000 in
include Z in
theorem gh_constant_rows (real : Baire_d J ω R) (th : Theta J R θ)
    (ord : M.IsOrdinal κ) (tk : M.mem θ κ)
    (ultra : Maximal_d (ℳ := M) κ U) (cc : Ed_complete_d κ κ U)
    (minimum : ∀ F, Fseq_space_d J ω ω F → GhDegreeMinimum Z R F) :
    GhConstantRows (M := M) R κ U := by
  obtain ⟨b,h⟩ := basis_exists Z real
  have eq := h.reals.1.eq_l Z.1 real.1
  have mn := minimum b.T (eq ▸ h.finite)
  intro P
  obtainₛ E,_er,e := ⟪i,j ∈ κ | GhRealSame(R,P,i,j)⟫ using J
  let T := b.T
  obtainₛ L,_lr,t := ⟪i,j ∈ κ | GhRealBelow(R,T,P,i,j)⟫ using J
  apply Classical.byContradiction
  intro no
  have small : GhSmallRows (M := M) κ U E := by
    intro i ik V vu all
    exact no ⟨i,ik,V,vu,fun j jv => ((e i j).mp (all j jv)).2.2⟩
  have refl i (ik : M.mem i κ) := (e i i).mpr ⟨ik,ik,fun _ _ => Iff.rfl⟩
  have sym i j (ik : M.mem i κ) (jk : M.mem j κ) (ij : Rd_entry_d i j E) :=
    (e j i).mpr ⟨jk,ik,fun x xr => (((e i j).mp ij).2.2 x xr).symm⟩
  have trans i j k (ik : M.mem i κ) (_ : M.mem j κ) (kk : M.mem k κ)
      (ij : Rd_entry_d i j E) (jk : Rd_entry_d j k E) :=
    (e i k).mpr ⟨ik,kk,fun x xr => (((e i j).mp ij).2.2 x xr).trans (((e j k).mp jk).2.2 x xr)⟩
  have total i j (ik : M.mem i κ) (jk : M.mem j κ) : Rd_entry_d i j L ∨ Rd_entry_d j i L :=
    (gh_real_compare Z mn P i j).imp
      (fun a => (t i j).mpr ⟨ik,jk,a⟩) (fun a => (t j i).mpr ⟨jk,ik,a⟩)
  obtain ⟨i,_,g,fn,bound,inj⟩ := gh_bounded_classes Z ord ultra cc small refl sym trans total tk
  obtain ⟨X,a⟩ := gh_scott_row Z R P i
  let w := b.w
  let B := b.U
  let V := b.V
  let N := b.E
  let d := b.d
  obtainₛ G,hg := ⟪R ∪ θ⟫
  obtainₛ D,_rel,read := ⟪r,l ∈ G | ∃ j Y, rd_entry0_sat_l(l,j,g) ∧ GhScottRow(R,P,j,Y) ∧
    GhReadCone(w,R,T,B,V,N,d,X,r,Y)⟫ using J
  apply gh_no_real_hit Z (D := D) th
  · intro l lt
    obtain ⟨j,_,lj⟩ := fn.2.1 l lt
    obtain ⟨Y,y⟩ := gh_scott_row Z R P j
    obtain ⟨r,rr,n⟩ := gh_read_cone Z h (B := Y) (A := X) (((t i j).mp (bound l j lj)).2.2 X Y a y)
    exact ⟨r,rr,(read r l).mpr ⟨(hg r).mpr (.inl rr),(hg l).mpr (.inr lt),j,Y,lj,y,n⟩⟩
  · intro r l m rl rm
    obtain ⟨_,_,j,Y,lj,y,n⟩ := (read r l).mp rl
    obtain ⟨_,_,k,_,mk,z,n'⟩ := (read r m).mp rm
    obtain rfl := gh_read_cone_unique Z h n n'
    exact inj l m j k lj mk ((e j k).mpr ⟨(fn.bound_l lj).2,(fn.bound_l mk).2,gh_real_same y z⟩)

#print axioms gh_scott_row
#print axioms gh_real_same
#print axioms gh_real_compare
#print axioms gh_constant_rows
end UltimateL.Intro.RankMarker
