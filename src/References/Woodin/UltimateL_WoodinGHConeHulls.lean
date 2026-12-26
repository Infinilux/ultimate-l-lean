import UltimateL_WoodinGHConeUnique

/-! Every singly generated hull is the image of internal ω.
The choice of values for unused indices is canonical. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded Pmax
variable {ω R N P o a X G : M.Domain} (real : Baire_d J ω R)
    (np : Npair_d J ω N) (zero : ∀ z, ¬ M.mem z o) (ow : M.mem o ω)
    (resp : GhResponses (M := M) ω R P)

set_predicate GhGenerates / ghGenerates_m (ω R N P o a X) in M using Z :=
  ⟪a ∈ X ∧ GhClosedReals(ω,R,N,P,o,X) ∧
    ∀ Y, a ∈ Y → GhClosedReals(ω,R,N,P,o,Y) → X ⊆ Y⟫

theorem gh_hull_exists (N P o : M.Domain) (ar : M.mem a R) :
    ∃ X, GhGenerates Z ω R N P o a X := by
  obtainₛ X,read := ⟪x ∈ R | ∀ Y, a ∈ Y → GhClosedReals(ω,R,N,P,o,Y) → x ∈ Y⟫
  have small Y (ay : M.mem a Y) (cy : GhClosedReals Z ω R N P o Y) : M.MemberSubset X Y :=
    fun x hx => ((read x).mp hx).2 Y ay cy
  refine ⟨X,(read a).mpr ⟨ar,fun _ h _ => h⟩,⟨fun x h => ((read x).mp h).1,?_⟩,small⟩
  intro i iw c cx x xx y yr op
  exact (read y).mpr ⟨yr,fun Y ay cy =>
    cy.2 i iw c (small Y ay cy c cx) x (small Y ay cy x xx) y yr op⟩

theorem gh_hull_eq {Y : M.Domain} (h : GhGenerates Z ω R N P o a X)
    (g : GhGenerates Z ω R N P o a Y) : X = Y :=
  Z.1.eq_of_same_members X Y fun x => ⟨h.2.2 Y g.1 g.2.1 x,g.2.2 X h.1 h.2.1 x⟩

include real np zero ow in
theorem gh_hull_enumeration (h : GhGenerates Z ω R N P o a X) :
    ∃ f, Fn0_d ω X f ∧ M.IsSetSurjectiveOnto J f ω X := by
  obtain ⟨D,d⟩ := gh_least_terms Z ω R N P o a
  obtainₛ Y,read := ⟪y ∈ R | ∃ u ∈ ω, rd_entry0_sat_l(u,y,D)⟫
  have ar := h.2.1.1 a h.1
  have ay := (read a).mpr ⟨ar,o,ow,(gh_terms_fixed Z d ow ar).mpr (.inl ⟨rfl,rfl⟩)⟩
  have sub := h.2.2 Y ay (gh_terms_range_closed Z real np d Y read)
  obtainₛ (point) f,ff,readf := ⟪i ∈ ω ↦ x ∈ X |
    (x ∈ X ∧ rd_entry0_sat_l(i,x,D)) ∨
    (GhEqual(x,a) ∧ ¬ ∃ z ∈ X, rd_entry0_sat_l(i,z,D))⟫ using J
  case value =>
    intro i _
    by_cases good : ∃ z, M.mem z X ∧ Rd_entry_d i z D
    · obtain ⟨z,zx,iz⟩ := good
      refine ⟨z,zx,.inl ⟨zx,iz⟩,?_⟩
      rintro t (⟨_,it⟩|⟨_,bad⟩)
      · exact gh_term_unique Z real np zero d iz it
      · exact (bad ⟨z,zx,iz⟩).elim
    · refine ⟨a,h.1,.inr ⟨rfl,good⟩,?_⟩
      rintro t (⟨tx,it⟩|⟨eq,_⟩)
      · exact (good ⟨t,tx,it⟩).elim
      · exact Eq.symm eq
  refine ⟨f,fn0_of_function_l K ff,fun x hx => ?_⟩
  obtain ⟨_,i,iw,ix⟩ := (read x).mp (sub x hx)
  exact ⟨i,iw,(readf i x).mpr ⟨iw,.inl ⟨hx,ix⟩⟩⟩

#print axioms gh_hull_exists
#print axioms gh_hull_eq
#print axioms gh_hull_enumeration
end UltimateL.Intro.RankMarker
