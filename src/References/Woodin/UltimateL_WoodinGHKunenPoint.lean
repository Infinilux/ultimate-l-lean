import UltimateL_WoodinGHConeOD
import UltimateL_WoodinGHCodingDerivation

/-! A countably complete ultrafilter accepts all its coded
requirements from a countable set of reals simultaneously. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
open UltimateL.Intro.WeakCollapse
variable {ω R D U κ V B F X f θ : M.Domain}
    (real : Baire_d J ω R) (fine : GhFineCountable Z ω R D U)
    (ord : M.IsOrdinal κ) (ultra : Maximal_d (ℳ := M) κ V)
    (cc : FilterZF.Cc_d ω κ V) (pow : M.IsPowerSetOf B κ)
    (chart : M.IsSetFunctionFromTo J F R B) (onto : M.IsSetSurjectiveOnto J F R B)

set_predicate GhSatisfiesCodes / ghSatisfiesCodes_m (F V X i) in M :=
  ⟪∀ x ∈ X, ∀ A ∈ V, rd_entry0_sat_l(x,A,F) → i ∈ A⟫

include ultra cc chart in
theorem gh_kunen_point (sub : M.MemberSubset X R)
    (small : ∃ g, Fn0_d ω X g ∧ M.IsSetSurjectiveOnto J g ω X) :
    ∃ i, M.mem i κ ∧ GhSatisfiesCodes (M := M) F V X i := by
  obtain ⟨g,fg,onto'⟩ := small
  obtainₛ (point) h,fh,read := ⟪n ∈ ω ↦ A ∈ V | ∃ x Y,
    rd_entry0_sat_l(n,x,g) ∧ rd_entry0_sat_l(x,Y,F) ∧
    ((Y ∈ V ∧ GhEqual(A,Y)) ∨ (¬ Y ∈ V ∧ GhEqual(A,κ)))⟫ using J
  case value =>
    intro n nw
    obtain ⟨x,xx,nx⟩ := fg.2.1 n nw
    obtain ⟨Y,_,xy⟩ := chart.2.2 x (sub x xx)
    by_cases h : M.mem Y V
    · refine ⟨Y,h,⟨x,Y,nx,xy,.inl ⟨h,rfl⟩⟩,?_⟩
      rintro A ⟨z,T,nz,zt,p⟩
      obtain rfl := (fn0_function_l K fg).1.2 _ _ _ nz nx
      obtain rfl := chart.1.2 _ _ _ zt xy
      exact Eq.symm (p.resolve_right (fun e => e.1 h)).2
    · refine ⟨κ,ultra.1.2.1,⟨x,Y,nx,xy,.inr ⟨h,rfl⟩⟩,?_⟩
      rintro A ⟨z,T,nz,zt,p⟩
      obtain rfl := (fn0_function_l K fg).1.2 _ _ _ nz nx
      obtain rfl := chart.1.2 _ _ _ zt xy
      exact Eq.symm (p.resolve_left (fun e => h e.1)).2
  obtain ⟨i,ik,hit⟩ := cc h (fn0_of_function_l K fh)
  refine ⟨i,ik,fun x xx A av xa => ?_⟩
  obtain ⟨n,nw,nx⟩ := onto' x xx
  exact hit n A nw ((read n A).mpr ⟨nw,x,A,nx,xa,.inl ⟨av,rfl⟩⟩)

set_predicate GhBestCode / ghBestCode_m (κ F V X i) in M :=
  ⟪i ∈ κ ∧ (GhSatisfiesCodes(F,V,X,i) ∨ ¬ ∃ j ∈ κ, GhSatisfiesCodes(F,V,X,j)) ∧
    ∀ j ∈ i, ¬ (GhSatisfiesCodes(F,V,X,j) ∨ ¬ ∃ l ∈ κ, GhSatisfiesCodes(F,V,X,l))⟫

include Z ord ultra in
theorem gh_kunen_selector (D F : M.Domain) :
    ∃ f, Fn0_d D κ f ∧ ∀ X i, Rd_entry_d X i f →
      (∃ j, M.mem j κ ∧ GhSatisfiesCodes (M := M) F V X j) →
      GhSatisfiesCodes (M := M) F V X i := by
  obtainₛ (point) g,fg,read := ⟪S ∈ D ↦ i ∈ κ | GhBestCode(κ,F,V,S,i)⟫ using J
  case value =>
    intro S _
    obtainₛ A,h := ⟪i ∈ κ | GhSatisfiesCodes(F,V,S,i) ∨ ¬ ∃ j ∈ κ, GhSatisfiesCodes(F,V,S,j)⟫
    have ne : ∃ i, M.mem i A := by
      by_cases ok : ∃ i, M.mem i κ ∧ GhSatisfiesCodes (M := M) F V S i
      · obtain ⟨i,ik,hi⟩ := ok
        exact ⟨i,(h i).mpr ⟨ik,.inl hi⟩⟩
      obtain ⟨i,ik⟩ := ultra.2.1 κ ultra.1.2.1
      exact ⟨i,(h i).mpr ⟨ik,.inr ok⟩⟩
    obtain ⟨i,ia,mn⟩ := KP.mem_minimal_exists_d K ne
    obtain ⟨ik,p⟩ := (h i).mp ia
    have least j ji q := mn j ((h j).mpr ⟨ord.transitive i ik j ji,q⟩) ji
    refine ⟨i,ik,⟨ik,p,least⟩,?_⟩
    rintro j ⟨jk,q,first⟩
    rcases ord.compare_eq_l Z.1 ik jk with eq|ij|ji
    · exact eq
    · exact (first i ij p).elim
    · exact (least j ji q).elim
  exact ⟨g,fn0_of_function_l K fg,fun S i si good =>
    ((read S i).mp si).2.2.1.resolve_right (fun h => h good)⟩

#print axioms gh_kunen_point
#print axioms gh_kunen_selector
end UltimateL.Intro.RankMarker
