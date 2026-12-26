import UltimateL_WoodinGHReflectingRanks

/-! Uniformize the choice charts without choosing codes along an
ordinal. The union of all solutions of the graph equations is itself
a solution since the successor operation commutes with unions. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded
variable {ω R θ F a b t u T H κ : M.Domain} (real : Baire_d J ω R)
    (tags : GhTags (M := M) R a b t u)

variable {G P U : M.Domain}

set_predicate GhPairNorm / ghPairNorm_m (ω R θ F G) in M using Z :=
  ⟪∀ z, z ∈ G ↔ ∃ r ∈ R, ∃ i ∈ θ, kpair0_sat_l(z,r,i) ∧
    ∃ x ∈ R, ∃ y ∈ R, GhSplit(ω,r,x,y) ∧ rd_entry0_sat_l(x,i,F)⟫

set_predicate GhEqns / ghEqns_m (ω R θ G P a b t u U) in M using Z :=
  ⟪∀ p y, p ∈ R → y ∈ R → (rd_entry0_sat_l(p,y,U) ↔
    GhEmit(ω,R,a,p,y) ∨ ∃ q ∈ R, GhGo(ω,R,θ,G,P,a,b,t,u,p,q) ∧ rd_entry0_sat_l(q,y,U))⟫

set_predicate GhUniform / ghUniform_m (ω R θ F P a b t u U) in M using Z :=
  ⟪∃ G, GhPairNorm(ω,R,θ,F,G) ∧ ∀ z, z ∈ U ↔ ∃ p ∈ R, ∃ y ∈ R,
    kpair0_sat_l(z,p,y) ∧ ∃ V, GhEqns(ω,R,θ,G,P,a,b,t,u,V) ∧ rd_entry0_sat_l(p,y,V)⟫

theorem gh_uniform_exists (ω R θ F P a b t u : M.Domain) :
    ∃ U, GhUniform Z ω R θ F P a b t u U := by
  obtainₛ X,x := ⟪R × θ⟫ using J
  obtainₛ G,g := ⟪z ∈ X | ∃ r ∈ R, ∃ i ∈ θ, kpair0_sat_l(z,r,i) ∧
    ∃ x ∈ R, ∃ y ∈ R, GhSplit(ω,r,x,y) ∧ rd_entry0_sat_l(x,i,F)⟫
  obtainₛ Y,y := ⟪R × R⟫ using J
  obtainₛ U,v := ⟪z ∈ Y | ∃ p ∈ R, ∃ y ∈ R,
    kpair0_sat_l(z,p,y) ∧ ∃ V, GhEqns(ω,R,θ,G,P,a,b,t,u,V) ∧ rd_entry0_sat_l(p,y,V)⟫
  exact ⟨U,G,fun z => (g z).trans (and_iff_right_of_imp fun ⟨r,rr,i,it,h,_⟩ =>
    (x z).mpr ⟨r,rr,i,it,h⟩),fun z => (v z).trans (and_iff_right_of_imp fun ⟨p,pr,s,sr,h,_⟩ =>
    (y z).mpr ⟨p,pr,s,sr,h⟩)⟩

theorem gh_uniform_unique {V} (v : GhUniform Z ω R θ F P a b t u U)
    (w : GhUniform Z ω R θ F P a b t u V) : U = V := by
  obtain ⟨G,g,h⟩ := v
  obtain ⟨L,l,k⟩ := w
  obtain rfl := Z.1.eq_of_same_members G L fun z => (g z).trans (l z).symm
  exact Z.1.eq_of_same_members U V fun z => (h z).trans (k z).symm

theorem gh_pair_norm_read (g : GhPairNorm Z ω R θ F G) {r i} :
    Rd_entry_d r i G ↔ M.mem r R ∧ M.mem i θ ∧
      ∃ x, M.mem x R ∧ ∃ y, M.mem y R ∧ GhSplit Z ω r x y ∧ Rd_entry_d x i F := by
  constructor
  · rintro ⟨z,p,h⟩
    obtain ⟨_,rr,_,it,q,k⟩ := (g z).mp h
    obtain ⟨rfl,rfl⟩ := J.injective p q
    exact ⟨rr,it,k⟩
  · rintro ⟨rr,it,k⟩
    obtain ⟨z,p⟩ := J.total r i
    exact ⟨z,p,(g z).mpr ⟨r,rr,i,it,p,k⟩⟩

theorem gh_uniform_programs (chart : GhUniform Z ω R θ F P a b t u U) :
    ∃ G, GhPairNorm Z ω R θ F G ∧ GhPrograms Z ω R θ G P a b t u U := by
  obtain ⟨G,g,h⟩ := chart
  have read p y (pr : M.mem p R) (yr : M.mem y R) : Rd_entry_d p y U ↔
      ∃ V, GhPrograms Z ω R θ G P a b t u V ∧ Rd_entry_d p y V := by
    constructor
    · rintro ⟨z,e,m⟩
      obtain ⟨_,_,_,_,r,k⟩ := (h z).mp m
      obtain ⟨rfl,rfl⟩ := J.injective e r
      exact k
    · intro k
      obtain ⟨z,e⟩ := J.total p y
      exact ⟨z,e,(h z).mpr ⟨p,pr,y,yr,e,k⟩⟩
  refine ⟨G,g,fun p y pr yr => (read p y pr yr).trans ⟨?_,?_⟩⟩
  · rintro ⟨V,prog,py⟩
    rcases (prog p y pr yr).mp py with emit|⟨q,qr,pq,qy⟩
    · exact .inl emit
    · exact .inr ⟨q,qr,pq,(read q y qr yr).mpr ⟨V,prog,qy⟩⟩
  · rintro (emit|⟨q,qr,pq,qy⟩)
    · obtain ⟨V,prog⟩ := gh_programs Z ω R θ G P a b t u
      exact ⟨V,prog,(prog p y pr yr).mpr (.inl emit)⟩
    · obtain ⟨V,prog,m⟩ := (read q y qr yr).mp qy
      exact ⟨V,prog,(prog p y pr yr).mpr (.inr ⟨q,qr,pq,m⟩)⟩

#print axioms gh_uniform_exists
#print axioms gh_uniform_unique
#print axioms gh_pair_norm_read
#print axioms gh_uniform_programs
end UltimateL.Intro.RankMarker
