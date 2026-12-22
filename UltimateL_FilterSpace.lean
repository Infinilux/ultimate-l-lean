import UltimateL_ResidualBranch

/-!
# A space of filters which read a real (Feng–Magidor–Woodin, §3.2)

The alphabet H, refinement relation L and digit table N are internal
sets. A point is an upward closed, directed subset of H reading exactly
one real. Basic opens ask whether a given letter belongs to the point.
No assertion of genericity is made about the points of this space.
-/

namespace UltimateL.Sealing.FMW
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Intro
universe u v
variable {M : Structure.{u}} {w R A H L N X τ f : M.Domain}

set_predicate Digit / digit_m (N h i j) in M :=
  ⟪∃ a, kpair0_sat_l(a,i,j) ∧ rd_entry0_sat_l(h,a,N)⟫

set_predicate Reads / reads_m (w N x r) in M :=
  ⟪∀ i ∈ w, ∀ j ∈ w, rd_entry0_sat_l(i,j,r) ↔ ∃ h ∈ x, Digit(N,h,i,j)⟫

set_predicate Point / point_m (w R H L N x) in M :=
  ⟪x ⊆ H ∧ (∃ h, h ∈ x) ∧
    (∀ h ∈ x, ∀ k ∈ H, rd_entry0_sat_l(h,k,L) → k ∈ x) ∧
    (∀ h ∈ x, ∀ k ∈ x, ∃ a ∈ x, rd_entry0_sat_l(a,h,L) ∧ rd_entry0_sat_l(a,k,L)) ∧
    ∃ r ∈ R, Reads(w,N,x,r)⟫

set_predicate IsOpen / isOpen_m (X D) in M :=
  ⟪D ⊆ X ∧ ∀ x ∈ D, ∃ h ∈ x, ∀ y ∈ X, h ∈ y → y ∈ D⟫

/-- The topology and the value function are ordinary sets in M. -/
structure Space (w R H L N X τ f : M.Domain) : Prop where
  points : ∀ x, M.mem x X ↔ Point (M := M) w R H L N x
  opens : ∀ D, M.mem D τ ↔ IsOpen (M := M) X D
  map : Fn0_d (M := M) X R f
  read : ∀ x r, Rd_entry_d (M := M) x r f ↔ M.mem x X ∧ M.mem r R ∧ Reads (M := M) w N x r

variable (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

theorem reads_equal (reals : Baire_d I w R) {x r s}
    (hr : M.mem r R) (hs : M.mem s R)
    (ar : Reads (M := M) w N x r) (as : Reads (M := M) w N x s) : r = s := by
  have sub {v y} (hv : M.mem v R) (av : Reads (M := M) w N x v)
      (ay : Reads (M := M) w N x y) : M.MemberSubset v y := by
    intro z hz
    obtain ⟨i,hi,j,hj,pair⟩ := (fn0_of_function_l (ZF.modelsKP Z) ((reals.2 v).mp hv)).1 z hz
    obtain ⟨b,hb,by'⟩ := (ay i hi j hj).mpr ((av i hi j hj).mp ⟨z,pair,hz⟩)
    exact (I.unique hb pair) ▸ by'
  exact Z.1.eq_of_same_members r s (fun a => ⟨sub hr ar as a,sub hs as ar a⟩)

theorem space_exists (reals : Baire_d I w R) (H L N : M.Domain) :
    ∃ X τ f, Space (M := M) w R H L N X τ f := by
  obtainₛ X,hX := ⟪x ∈ 𝒫(H) | Point(w,R,H,L,N,x)⟫
  obtainₛ τ,hτ := ⟪D ∈ 𝒫(X) | IsOpen(X,D)⟫
  obtainₛ f,hf,read := ⟪x ∈ X ↦ r ∈ R | r ∈ R ∧ Reads(w,N,x,r)⟫ using (I)
  case total => exact fun x hx => ((hX x).mp hx).2.2.2.2.2
  case unique =>
    exact fun _ _ _ _ h k => reads_equal Z reals h.1 k.1 h.2 k.2
  exact ⟨X,τ,f,fun x => (hX x).trans ⟨And.right,fun h => ⟨h.1,h⟩⟩,
    fun D => (hτ D).trans ⟨And.right,fun h => ⟨h.1,h⟩⟩,fn0_of_function_l (ZF.modelsKP Z) hf,read⟩

namespace Space
variable (s : Space (M := M) w R H L N X τ f)
include s

include Z in
theorem topology : Topology (M := M) X τ := by
  refine ⟨⟨(s.opens X).mpr ⟨fun _ h => h,?_⟩,fun D hD => ((s.opens D).mp hD).1,?_⟩,?_⟩
  · intro x hx
    obtain ⟨h,hh⟩ := ((s.points x).mp hx).2.1
    exact ⟨h,hh,fun _ hy _ => hy⟩
  · intro B hB C hC
    obtainₛ D,hD := ⟪x ∈ X | x ∈ B ∧ x ∈ C⟫
    refine ⟨D,(s.opens D).mpr ⟨fun x hx => ((hD x).mp hx).1,?_⟩,
      fun x hx => (hD x).trans (and_iff_right hx)⟩
    intro x hx
    obtain ⟨hx',xb,xc⟩ := (hD x).mp hx
    have px := (s.points x).mp hx'
    obtain ⟨h,hh,h'⟩ := ((s.opens B).mp hB).2 x xb
    obtain ⟨k,hk,k'⟩ := ((s.opens C).mp hC).2 x xc
    obtain ⟨a,ha,ah,ak⟩ := px.2.2.2.1 h hh k hk
    refine ⟨a,ha,?_⟩
    intro y hy ay
    have up := ((s.points y).mp hy).2.2.1 a ay
    exact (hD y).mpr ⟨hy,h' y hy (up h (px.1 h hh) ah),k' y hy (up k (px.1 k hk) ak)⟩
  · intro B sub
    obtainₛ D,hD := ⟪x ∈ X | ∃ C ∈ B, x ∈ C⟫
    refine ⟨D,(s.opens D).mpr ⟨fun x hx => ((hD x).mp hx).1,?_⟩,
      fun x hx => (hD x).trans (and_iff_right hx)⟩
    intro x hx
    obtain ⟨_,C,hC,xc⟩ := (hD x).mp hx
    obtain ⟨a,ha,all⟩ := ((s.opens C).mp (sub C hC)).2 x xc
    exact ⟨a,ha,fun y hy ay => (hD y).mpr ⟨hy,C,hC,all y hy ay⟩⟩

include Z in
theorem continuous : Continuous (M := M) w R X τ f := by
  refine ⟨s.map,?_⟩
  intro i hi j hj
  obtainₛ D,hD := ⟪x ∈ X | ∃ r ∈ R, rd_entry0_sat_l(x,r,f) ∧ rd_entry0_sat_l(i,j,r)⟫
  refine ⟨D,(s.opens D).mpr ⟨fun x hx => ((hD x).mp hx).1,?_⟩,
    fun x hx => (hD x).trans (and_iff_right hx)⟩
  intro x hx
  obtain ⟨_,r,_,xr,ij⟩ := (hD x).mp hx
  obtain ⟨a,ax,ad⟩ := (((s.read x r).mp xr).2.2 i hi j hj).mp ij
  refine ⟨a,ax,?_⟩
  intro y hy ay
  obtain ⟨t,ht,yt⟩ := s.map.2.1 y hy
  exact (hD y).mpr ⟨hy,t,ht,yt,(((s.read y t).mp yt).2.2 i hi j hj).mpr ⟨a,ay,ad⟩⟩

include Z in
theorem basic (h : M.Domain) :
    ∃ B, M.mem B τ ∧ ∀ x, M.mem x B ↔ M.mem x X ∧ M.mem h x := by
  obtainₛ B,hB := ⟪x ∈ X | h ∈ x⟫
  exact ⟨B,(s.opens B).mpr ⟨fun x hx => ((hB x).mp hx).1,
    fun x hx => ⟨h,((hB x).mp hx).2,fun y hy ky => (hB y).mpr ⟨hy,ky⟩⟩⟩,hB⟩

end Space

/-- The open cone of h sits inside D. An empty cone is permitted. -/
set_predicate Inside / inside_m (X h D) in M :=
  ⟪∀ x ∈ X, h ∈ x → x ∈ D⟫

/-- Reflexivity and transitivity on the codes. -/
structure Refines (H L : M.Domain) : Prop where
  refl : ∀ h, M.mem h H → Rd_entry_d (M := M) h h L
  trans : ∀ {a b c}, Rd_entry_d (M := M) a b L → Rd_entry_d (M := M) b c L →
    Rd_entry_d (M := M) a c L

namespace Space
variable (s : Space (M := M) w R H L N X τ f)
include s

theorem downward {h k D} (hk : Rd_entry_d (M := M) h k L) (hkH : M.mem k H)
    (inD : Inside (M := M) X k D) : Inside (M := M) X h D :=
  fun x hx y => inD x hx (((s.points x).mp hx).2.2.1 h y k hkH hk)

theorem refine {h x D} (hD : M.mem D τ) (hx : M.mem x D) (hx' : M.mem h x) :
    ∃ k, M.mem k H ∧ Rd_entry_d (M := M) k h L ∧ Inside (M := M) X k D := by
  obtain ⟨sub,op⟩ := (s.opens D).mp hD
  have pt := (s.points x).mp (sub x hx)
  obtain ⟨a,ha,inside⟩ := op x hx
  obtain ⟨k,hk,kh,ka⟩ := pt.2.2.2.1 h hx' a ha
  exact ⟨k,pt.1 k hk,kh,s.downward ka (pt.1 a ha) inside⟩

include Z in
theorem dense_refine (l : Refines (M := M) H L) {h D} (hh : M.mem h H)
    (hD : M.mem D τ) (dense : Dense (M := M) τ D) :
    ∃ k, M.mem k H ∧ Rd_entry_d (M := M) k h L ∧ Inside (M := M) X k D := by
  obtain ⟨B,hB,read⟩ := s.basic Z h
  by_cases ne : ∃ x, M.mem x B
  · obtain ⟨x,hx⟩ := ne
    obtain ⟨y,hy,yd⟩ := dense B hB x hx
    exact s.refine hD yd ((read y).mp hy).2
  · exact ⟨h,hh,l.refl _ hh,fun x hx k => (ne ⟨x,(read x).mpr ⟨hx,k⟩⟩).elim⟩

theorem side_refine (l : Refines (M := M) H L) {h D B} (hh : M.mem h H)
    (hD : M.mem D τ) (comp : ∀ x, M.mem x B ↔ M.mem x X ∧ ¬ M.mem x D) :
    ∃ k, M.mem k H ∧ Rd_entry_d (M := M) k h L ∧
      (Inside (M := M) X k D ∨ Inside (M := M) X k B) := by
  by_cases ne : ∃ x, M.mem x D ∧ M.mem h x
  · obtain ⟨x,hx,hx'⟩ := ne
    obtain ⟨k,hk,kh,inD⟩ := s.refine hD hx hx'
    exact ⟨k,hk,kh,.inl inD⟩
  · exact ⟨h,hh,l.refl _ hh,.inr (fun x hx k => (comp x).mpr ⟨hx,fun a => ne ⟨x,a,k⟩⟩)⟩

end Space

end UltimateL.Sealing.FMW
