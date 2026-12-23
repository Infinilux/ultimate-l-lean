import UltimateL_WoodinGHConeRead
import UltimateL_WoodinGHMeasureClasses

/-! Compare arbitrary families on the product of a signed degree
class and the reals. Each possible base in the class gives a real
presentation of a row. Compare all presentations on the upper side,
so that no uniform choice of bases or reductions is needed. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Intro.Wadge UltimateL.Intro.Remark44.Bounded

set_predicate GhAtPair / ghAtPair_m (P i B y) in M :=
  ⟪∃ q, kpair0_sat_l(q,B,y) ∧ rd_entry0_sat_l(i,q,P)⟫

set_predicate GhSameRow / ghSameRow_m (Y R P i j) in M :=
  ⟪∀ B ∈ Y, ∀ y ∈ R, GhAtPair(P,i,B,y) ↔ GhAtPair(P,j,B,y)⟫

set_predicate GhConePull / ghConePull_m (ω R T U V E d Y P i A X) in M using Z, Z.1, J :=
  ⟪∀ x, x ∈ X ↔ x ∈ R ∧ ∃ c ∈ R, ∃ y ∈ R, GhSplit(ω,x,c,y) ∧
    ∃ B ∈ Y, GhReadCone(ω,R,T,U,V,E,d,A,c,B) ∧ GhAtPair(P,i,B,y)⟫

set_predicate GhConeBelow / ghConeBelow_m (ω R T U V E d Y P i j) in M using Z, Z.1, J :=
  ⟪∀ A ∈ Y, ∀ X, GhConePull(ω,R,T,U,V,E,d,Y,P,i,A,X) →
    ∃ B ∈ Y, ∃ W, GhConePull(ω,R,T,U,V,E,d,Y,P,j,B,W) ∧ GhRed_d(R,T,W,X)⟫

variable {b : Basis M} {R Y P i j X A : M.Domain} (basis : b.Valid Z R)
    (cover : ∀ B C, M.mem B Y → M.mem C Y → GhSignedReducible Z R b.T B C)

include Z in
theorem gh_cone_pull (b : Basis M) (R Y P i A : M.Domain) :
    ∃ X, GhConePull Z b.w R b.T b.U b.V b.E b.d Y P i A X := by
  let w := b.w
  let T := b.T
  let U := b.U
  let V := b.V
  let E := b.E
  let d := b.d
  obtainₛ X,h := ⟪x ∈ R | ∃ c ∈ R, ∃ y ∈ R, GhSplit(w,x,c,y) ∧
    ∃ B ∈ Y, GhReadCone(w,R,T,U,V,E,d,A,c,B) ∧ GhAtPair(P,i,B,y)⟫ using J
  exact ⟨X,h⟩

include basis cover in
theorem gh_cone_faithful (ay : M.mem A Y)
    (h : GhConePull Z b.w R b.T b.U b.V b.E b.d Y P i A X)
    (k : GhConePull Z b.w R b.T b.U b.V b.E b.d Y P j A X) :
    GhSameRow (M := M) Y R P i j := by
  intro B by' y yr
  obtain ⟨c,cr,read⟩ := gh_read_cone Z basis (cover B A by' ay)
  obtain ⟨x,xr,sp⟩ := gh_split_pair Z basis.reals cr yr
  have test l (p : GhConePull Z b.w R b.T b.U b.V b.E b.d Y P l A X) :
      M.mem x X ↔ GhAtPair (M := M) P l B y := by
    refine ⟨?_,fun hit => (p x).mpr ⟨xr,c,cr,y,yr,sp,B,by',read,hit⟩⟩
    intro hx
    obtain ⟨_,_,_,_,_,sp',_,_,read',hit⟩ := (p x).mp hx
    obtain ⟨rfl,rfl⟩ := gh_split_eq Z basis.reals.1 sp sp'
    obtain rfl := gh_read_cone_unique Z basis read read'
    exact hit
  exact (test i h).symm.trans (test j k)

include Z in
theorem gh_pair_degrees {T D : M.Domain} (minimum : GhDegreeMinimum Z R T)
    (xr : M.MemberSubset X R) (dr : M.MemberSubset D R) :
    GhSignedReducible Z R T X D ∨ GhSignedReducible Z R T D X := by
  obtainₛ G,g := ⟪{X,D}⟫
  have sub B (bg : M.mem B G) : M.MemberSubset B R := by
    rcases (g B).mp bg with rfl|rfl
    · exact xr
    · exact dr
  have xg := (g X).mpr (.inl rfl)
  have dg := (g D).mpr (.inr rfl)
  obtain ⟨B,bg,h⟩ := minimum G sub ⟨X,xg⟩
  rcases (g B).mp bg with rfl|rfl
  · exact .inl (h D dg)
  · exact .inr (h X xg)

include Z in
theorem gh_cone_comparable (b : Basis M) (minimum : GhDegreeMinimum Z R b.T) (Y P i j : M.Domain) :
    GhConeBelow Z b.w R b.T b.U b.V b.E b.d Y P i j ∨
      GhConeBelow Z b.w R b.T b.U b.V b.E b.d Y P j i := by
  by_cases h : GhConeBelow Z b.w R b.T b.U b.V b.E b.d Y P i j
  · exact .inl h
  right
  intro A ay X a
  apply Classical.byContradiction
  intro no
  apply h
  intro B by' D d
  have xr : M.MemberSubset X R := fun x hx => ((a x).mp hx).1
  have dr : M.MemberSubset D R := fun x hx => ((d x).mp hx).1
  exact ⟨A,ay,X,a,(gh_pair_degrees Z minimum xr dr).resolve_right (fun r => no ⟨B,by',D,d,r⟩)⟩

#print axioms gh_cone_pull
#print axioms gh_cone_faithful
#print axioms gh_pair_degrees
#print axioms gh_cone_comparable
end UltimateL.Intro.RankMarker
