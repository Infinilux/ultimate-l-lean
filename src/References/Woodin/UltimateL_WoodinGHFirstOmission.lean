import UltimateL_WoodinGHNormalDerivation

/-! If any set of reals lacks a presentation, the least omitted
signed degree cuts out exactly the presented sets. One internal
partial function on the reals covers this entire initial segment. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
open UltimateL.Intro.WeakCollapse
variable {ω R θ A E J₀ : M.Domain} (real : Baire_d J ω R) (ad : AD_d J) (dc : Dc_d J ω)
    (th : Theta J R θ)

open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.Wadge
variable {I C : M.Domain} (index : Fseq_space_d J ω ω I) (minimum : GhDegreeMinimum Z R I)

set_predicate GhInitial / ghInitial_m (w R θ C) in M using Z, Z.1, J :=
  ⟪∀ Y, Y ∈ C ↔ Y ⊆ R ∧ GhPresented(w,R,θ,Y)⟫

include Z in
theorem gh_initial (ω R θ : M.Domain) : ∃ C, GhInitial Z ω R θ C := by
  obtainₛ P,p := ⟪𝒫(R)⟫
  obtainₛ C,c := ⟪Y ∈ P | GhPresented(ω,R,θ,Y)⟫ using J
  exact ⟨C,fun Y => (c Y).trans (and_congr (p Y) Iff.rfl)⟩

include real ad dc th index minimum in
theorem gh_first_omission (sub : M.MemberSubset A R) (fail : ¬ GhPresented Z ω R θ A) :
    ∃ U, M.MemberSubset U R ∧ ¬ GhPresented Z ω R θ U ∧
      ∀ E, M.MemberSubset E R →
        (GhPresented Z ω R θ E ↔ ¬ GhSignedReducible Z R I U E) := by
  obtainₛ P,p := ⟪𝒫(R)⟫
  obtainₛ D,d := ⟪Y ∈ P | ¬ GhPresented(ω,R,θ,Y)⟫ using J
  obtain ⟨U,u,least⟩ := minimum D (fun Y y => (p Y).mp ((d Y).mp y).1)
    ⟨A,(d A).mpr ⟨(p A).mpr sub,fail⟩⟩
  obtain ⟨up,no⟩ := (d U).mp u
  exact ⟨U,(p U).mp up,no,fun Y yr =>
    ⟨fun h le => no (gh_presented_down Z real ad dc th index h le),
     fun h => Classical.byContradiction fun neg => h (least Y ((d Y).mpr ⟨(p Y).mpr yr,neg⟩))⟩⟩

include real ad dc th index minimum in
theorem gh_initial_cover (initial : GhInitial Z ω R θ C) (sub : M.MemberSubset A R)
    (fail : ¬ GhPresented Z ω R θ A) : GhPoolCover Z R C := by
  obtain ⟨b,basis⟩ := basis_exists Z real
  have eq := basis.reals.1.eq_l Z.1 real.1
  have same : b.T = I := Z.1.eq_of_same_members _ _ fun s => (basis.finite s).trans
    (by rw [eq]; exact (index s).symm)
  let w := b.w
  let T := b.T
  let U := b.U
  let V := b.V
  let L := b.E
  let d := b.d
  obtainₛ W,union := ⟪R ∪ C⟫
  obtainₛ G,rel,read := ⟪r,Y ∈ W | r ∈ R ∧ Y ∈ C ∧ GhReadCone(w,R,T,U,V,L,d,A,r,Y)⟫ using J
  refine ⟨G,⟨rel.1,fun r Y B ry rb =>
    gh_read_cone_unique Z basis ((read r Y).mp ry).2.2.2.2 ((read r B).mp rb).2.2.2.2⟩,?_⟩
  intro Y yc
  obtain ⟨yr,h⟩ := (initial Y).mp yc
  have red : GhSignedReducible Z R b.T Y A := by
    rw [same]
    exact (gh_pair_degrees Z minimum yr sub).resolve_right fun le =>
      fail (gh_presented_down Z real ad dc th index h le)
  obtain ⟨r,rr,hit⟩ := gh_read_cone Z basis red
  exact ⟨r,rr,(read r Y).mpr ⟨(union r).mpr (.inl rr),(union Y).mpr (.inr yc),rr,yc,hit⟩⟩

#print axioms gh_initial
#print axioms gh_first_omission
#print axioms gh_initial_cover
end UltimateL.Intro.RankMarker
