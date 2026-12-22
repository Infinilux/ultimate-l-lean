import UltimateL_WoodinGHConeComparison

/-! Bounded families of pairwise distinct rows have length below Θ.
A single real codes both the base used for a row and the reduction
to the fixed upper presentation. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Intro.Wadge UltimateL.Intro.Remark44.Bounded

set_predicate GhRowName / ghRowName_m (ω R T U V E d Y P A X r i) in M using Z, Z.1, J :=
  ⟪∃ s t, GhSplit(ω,r,s,t) ∧ ∃ B ∈ Y, GhReadCone(ω,R,T,U,V,E,d,A,s,B) ∧
    ∃ W, GhReadCone(ω,R,T,U,V,E,d,X,t,W) ∧ GhConePull(ω,R,T,U,V,E,d,Y,P,i,B,W)⟫

variable {b : Basis M} {R Y P i j X A r θ g : M.Domain} (basis : b.Valid Z R)
    (cover : ∀ B C, M.mem B Y → M.mem C Y → GhSignedReducible Z R b.T B C)

include basis cover in
theorem gh_row_name_eq (h : GhRowName Z b.w R b.T b.U b.V b.E b.d Y P A X r i)
    (k : GhRowName Z b.w R b.T b.U b.V b.E b.d Y P A X r j) :
    GhSameRow (M := M) Y R P i j := by
  obtain ⟨s,t,sp,B,by',cb,W,cw,p⟩ := h
  obtain ⟨_,_,sp',_,_,cb',_,cw',q⟩ := k
  obtain ⟨rfl,rfl⟩ := gh_split_eq Z basis.reals.1 sp sp'
  obtain rfl := gh_read_cone_unique Z basis cb cb'
  obtain rfl := gh_read_cone_unique Z basis cw cw'
  exact gh_cone_faithful Z basis cover by' p q

include basis cover in
theorem gh_row_name_exists (ay : M.mem A Y)
    (h : GhConePull Z b.w R b.T b.U b.V b.E b.d Y P i A X)
    (lo : GhConeBelow Z b.w R b.T b.U b.V b.E b.d Y P i j) :
    ∃ r, M.mem r R ∧ GhRowName Z b.w R b.T b.U b.V b.E b.d Y P A X r j := by
  obtain ⟨B,by',W,p,red⟩ := lo A ay X h
  obtain ⟨s,sr,cb⟩ := gh_read_cone Z basis (cover B A by' ay)
  obtain ⟨t,tr,cw⟩ := gh_read_cone Z basis (B := W) (A := X) red
  obtain ⟨r,rr,sp⟩ := gh_split_pair Z basis.reals sr tr
  exact ⟨r,rr,s,t,sp,B,by',cb,W,cw,p⟩

include Z in
theorem gh_no_real_hit {D : M.Domain} (th : Theta J R θ)
    (onto : ∀ l, M.mem l θ → ∃ r, M.mem r R ∧ Rd_entry_d r l D)
    (unique : ∀ r l m, Rd_entry_d r l D → Rd_entry_d r m D → l = m) : False := by
  obtain ⟨a,ath⟩ := th.2.1.1
  obtainₛ (point) f,ff,read := ⟪r ∈ R ↦ l ∈ θ | (l ∈ θ ∧ rd_entry0_sat_l(r,l,D)) ∨
    (GhEqual(l,a) ∧ ¬ ∃ m ∈ θ, rd_entry0_sat_l(r,m,D))⟫ using J
  case value =>
    intro r _
    by_cases hit : ∃ l, M.mem l θ ∧ Rd_entry_d r l D
    · obtain ⟨l,lt,rl⟩ := hit
      exact ⟨l,lt,.inl ⟨lt,rl⟩,fun m h => unique r l m rl
        (h.resolve_right (fun no => no.2 ⟨l,lt,rl⟩)).2⟩
    · exact ⟨a,ath,.inr ⟨rfl,hit⟩,fun m h => Eq.symm (h.resolve_left (fun b => hit ⟨m,b⟩)).1⟩
  apply th.2.1.2
  refine ⟨f,ff,?_⟩
  intro l lt
  obtain ⟨r,rr,rl⟩ := onto l lt
  exact ⟨r,rr,(read r l).mpr ⟨rr,.inl ⟨lt,rl⟩⟩⟩

include basis cover in
theorem gh_no_bounded_classes (th : Theta J R θ) (ay : M.mem A Y) {κ : M.Domain}
    (fn : Fn0_d θ κ g)
    (bound : ∀ l j, Rd_entry_d l j g → GhConeBelow Z b.w R b.T b.U b.V b.E b.d Y P i j)
    (inj : ∀ l m j k, Rd_entry_d l j g → Rd_entry_d m k g → GhSameRow (M := M) Y R P j k → l = m) :
    False := by
  obtain ⟨X,p⟩ := gh_cone_pull Z b R Y P i A
  let w := b.w
  let T := b.T
  let U := b.U
  let V := b.V
  let E := b.E
  let d := b.d
  obtainₛ G,h := ⟪R ∪ θ⟫
  obtainₛ D,_rel,read := ⟪r,l ∈ G | ∃ j, rd_entry0_sat_l(l,j,g) ∧
    GhRowName(w,R,T,U,V,E,d,Y,P,A,X,r,j)⟫ using J
  apply gh_no_real_hit Z (D := D) th
  · intro l lt
    obtain ⟨j,_,lj⟩ := fn.2.1 l lt
    obtain ⟨r,rr,n⟩ := gh_row_name_exists Z basis cover ay p (bound l j lj)
    exact ⟨r,rr,(read r l).mpr ⟨(h r).mpr (.inl rr),(h l).mpr (.inr lt),j,lj,n⟩⟩
  · intro r l m rl rm
    obtain ⟨_,_,j,lj,n⟩ := (read r l).mp rl
    obtain ⟨_,_,k,mk,n'⟩ := (read r m).mp rm
    exact inj l m j k lj mk (gh_row_name_eq Z basis cover n n')

#print axioms gh_row_name_eq
#print axioms gh_row_name_exists
#print axioms gh_no_real_hit
#print axioms gh_no_bounded_classes
end UltimateL.Intro.RankMarker
