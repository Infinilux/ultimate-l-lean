import UltimateL_WoodinGHBookExpand

/-! Adjoin one named object, preserving the old enumeration on a disjoint real slice. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded Pmax InnerModel.Relative

variable {w R θ A B C D G E F I J₀ H L P Q S T U V W X Y N o r i j k s t b x y z : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
variable {π f g h u v α β γ : M.Domain → M.Domain} {n m : Nat}
    {p q : M.Domain → M.Domain → Prop}
variable (book : GhBook Z w R θ π)

variable {a c d e j₁ t₁ O H₁ : M.Domain} {l r τ δ : M.Domain → M.Domain}
    (ew : M.mem e w) (ez : ∀ i, ¬ M.mem i e)
    (coord : GhCoordinates (M := M) w l r)
    (spl : ∀ x, Fn0_d w w x → GhSplit Z w x (l x) (r x))
    (top : GhPointclass Z w R θ (fun _ => True))

set_predicate GhIncludeValue / ghIncludeValue_m (w d T F x y) in M using Z, Z.1, J :=
  ⟪∃ a b, GhSplit(w,x,a,b) ∧
    ((Formula.satisfies_extensionalEq_iff_eq(a,d) ∧ Formula.satisfies_extensionalEq_iff_eq(y,T)) ∨
     (¬ Formula.satisfies_extensionalEq_iff_eq(a,d) ∧ rd_entry0_sat_l(b,y,F)))⟫

set_predicate GhAdjoin / ghAdjoin_m (w R d T F G) in M using Z, Z.1, J :=
  ⟪Formula.satisfies_isRelation_iff(G) ∧
    ∀ x y, rd_entry0_sat_l(x,y,G) ↔ x ∈ R ∧ GhIncludeValue(w,d,T,F,x,y)⟫

include real in
theorem gh_include_read (split : GhSplit Z w x a b) :
    GhIncludeValue Z w d T F x y ↔ (a = d ∧ y = T) ∨ (a ≠ d ∧ Rd_entry_d b y F) := by
  refine ⟨?_,fun h => ⟨a,b,split,h⟩⟩
  rintro ⟨a',b',ab,h⟩
  obtain ⟨rfl,rfl⟩ := gh_split_eq Z real.1 split ab
  exact h

theorem gh_adjoin_unique (a : GhAdjoin Z w R d T F G) (b : GhAdjoin Z w R d T F H) : G = H :=
  a.1.eq_of_pairMember_iff Z.1 b.1 (fun x y => (a.2 x y).trans (b.2 x y).symm)

include real in
theorem gh_adjoin_exists (fn : Fn0_d R U F) (un : ∀ y, M.mem y V ↔ M.mem y U ∨ y = T)
    (d : M.Domain) : ∃ G, Fn0_d R V G ∧ GhAdjoin Z w R d T F G := by
  obtain ⟨l,r,co,split⟩ := gh_coordinates_split Z real
  obtainₛ (point) G,fg,read := ⟪x ∈ R ↦ y ∈ V | GhIncludeValue(w,d,T,F,x,y)⟫ using J
  case value =>
    intro x xr
    have xf := fn0_of_function_l K ((real.2 _).mp xr)
    have h y := gh_include_read Z real (y := y) (d := d) (T := T) (F := F) (split x xf)
    by_cases eq : l x = d
    · refine ⟨T,(un T).mpr (.inr rfl),(h T).mpr (.inl ⟨eq,rfl⟩),?_⟩
      exact fun y m => (((h y).mp m).resolve_right (fun k => k.1 eq)).2.symm
    obtain ⟨u,uu,ru⟩ := fn.2.1 _ ((real.2 _).mpr (fn0_function_l K (co.2.1.2.2 x xf)))
    refine ⟨u,(un u).mpr (.inl uu),(h u).mpr (.inr ⟨eq,ru⟩),?_⟩
    exact fun y m => (fn0_function_l K fn).1.2 _ _ _ ru
      (((h y).mp m).resolve_left (fun k => eq k.1)).2
  exact ⟨G,fn0_of_function_l K fg,fg.1.1,read⟩

include real in
theorem gh_other_tag (d : M.Domain) : ∃ a, M.mem a R ∧ a ≠ d := by
  obtain ⟨x,xr,y,yr,ne⟩ := UltimateL.Intro.Remark44.distinct Z real
  by_cases h : x = d
  · exact ⟨y,yr,h ▸ ne.symm⟩
  exact ⟨x,xr,h⟩

include real in
theorem gh_adjoin_onto (dr : M.mem d R) (en : GhBookOnto (M := M) R U F)
    (un : ∀ y, M.mem y V ↔ M.mem y U ∨ y = T) (adj : GhAdjoin Z w R d T F G) :
    GhBookOnto (M := M) R V G := by
  obtain ⟨G',gf,adj'⟩ := gh_adjoin_exists Z real en.1 un d
  obtain rfl := gh_adjoin_unique Z adj adj'
  obtain ⟨l,r,co,split⟩ := gh_coordinates_split Z real
  refine ⟨gf,?_⟩
  intro y yv
  have code {a b} (ar : M.mem a R) (br : M.mem b R)
      (h : (a = d ∧ y = T) ∨ (a ≠ d ∧ Rd_entry_d b y F)) :
      ∃ x, M.mem x R ∧ Rd_entry_d x y G := by
    obtain ⟨x,xf,ax,bx⟩ := co.2.2 _ _ (fn0_of_function_l K ((real.2 _).mp ar))
      (fn0_of_function_l K ((real.2 _).mp br))
    have xr := (real.2 _).mpr (fn0_function_l K xf)
    exact ⟨x,xr,(adj.2 x y).mpr ⟨xr,a,b,ax ▸ bx ▸ split x xf,h⟩⟩
  rcases (un y).mp yv with yu | eq
  · obtain ⟨a,ar,ne⟩ := gh_other_tag Z real d
    obtain ⟨b,br,by'⟩ := en.2 y yu
    exact code ar br (.inr ⟨ne,by'⟩)
  exact code dr dr (.inl ⟨rfl,eq⟩)

#print axioms gh_include_read
#print axioms gh_adjoin_unique
#print axioms gh_adjoin_exists
#print axioms gh_other_tag
#print axioms gh_adjoin_onto
end UltimateL.Intro.RankMarker
