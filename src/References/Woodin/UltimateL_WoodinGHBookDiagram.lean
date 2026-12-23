import UltimateL_WoodinGHBookChoice
import UltimateL_WoodinGHSliceReads

/-! A diagram is an internal real surjection with a homogeneous inverse image of membership. External evaluations below are only used to read unique values of that function. -/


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

set_predicate GhBookOnto / ghBookOnto_m (R U F) in M using Z.1 :=
  ⟪Fn0_d(R,U,F) ∧ ∀ y ∈ U, ∃ x ∈ R, rd_entry0_sat_l(x,y,F)⟫

set_predicate GhMemberDiagram / ghMemberDiagram_m (w R F E) in M using Z, Z.1, J :=
  ⟪∀ x ∈ R, ∀ a ∈ R, ∀ b ∈ R, GhSplit(w,x,a,b) →
    (x ∈ E ↔ ∃ y z, rd_entry0_sat_l(a,y,F) ∧ rd_entry0_sat_l(b,z,F) ∧ y ∈ z)⟫

set_predicate GhDiagram / ghDiagram_m (w R θ U F) in M using Z, Z.1, J :=
  ⟪GhBookOnto(R,U,F) ∧ ∃ E, GhPresented(w,R,θ,E) ∧ GhMemberDiagram(w,R,F,E)⟫

def GhMapRead (w F : M.Domain) (π : M.Domain → M.Domain) : Prop :=
  ∀ x, Fn0_d w w x → ∀ y, Rd_entry_d x y F ↔ y = π x

include real in
theorem gh_map_read (fn : Fn0_d R U F) : ∃ π, GhMapRead (M := M) w F π := by
  have one (x : M.Domain) : ∃ y, Fn0_d w w x → Rd_entry_d x y F := by
    by_cases h : Fn0_d w w x
    · obtain ⟨y,_,ent⟩ := fn.2.1 x ((real.2 _).mpr (fn0_function_l K h))
      exact ⟨y,fun _ => ent⟩
    exact ⟨x,fun f => (h f).elim⟩
  let π x := Classical.choose (one x)
  refine ⟨π,?_⟩
  intro x xf y
  have ent : Rd_entry_d x (π x) F := Classical.choose_spec (one x) xf
  exact ⟨fun xy => (fn0_function_l K fn).1.2 _ _ _ xy ent,fun e => e.symm ▸ ent⟩

include real in
theorem gh_map_listed (en : GhBookOnto (M := M) R U F) (ev : GhMapRead (M := M) w F π) :
    GhListed (M := M) R π y ↔ M.mem y U := by
  constructor
  · rintro ⟨x,xr,rfl⟩
    exact (en.1.bound_l ((ev _ (fn0_of_function_l K ((real.2 _).mp xr)) _).mpr rfl)).2
  intro yu
  obtain ⟨x,xr,xy⟩ := en.2 y yu
  exact ⟨x,xr,((ev _ (fn0_of_function_l K ((real.2 _).mp xr)) _).mp xy).symm⟩

include real in
theorem gh_map_down (tr : M.TransitiveSet U) (en : GhBookOnto (M := M) R U F)
    (ev : GhMapRead (M := M) w F π) :
    ∀ x, Fn0_d w w x → ∀ y, M.mem y (π x) → ∃ u, M.mem u R ∧ π u = y :=
  fun x xf y m => (gh_map_listed Z real en ev).mpr
    (tr _ (en.1.bound_l ((ev x xf _).mpr rfl)).2 y m)

theorem gh_map_edge (ev : GhMapRead (M := M) w F π) (af : Fn0_d w w a) (bf : Fn0_d w w b) :
    (∃ y z, Rd_entry_d a y F ∧ Rd_entry_d b z F ∧ M.mem y z) ↔ M.mem (π a) (π b) := by
  constructor
  · rintro ⟨y,z,ay,bz,m⟩
    exact (ev a af y).mp ay ▸ (ev b bf z).mp bz ▸ m
  exact fun m => ⟨_,_,(ev a af _).mpr rfl,(ev b bf _).mpr rfl,m⟩

include real in
theorem gh_diagram_intro (en : GhBookOnto (M := M) R U F) (ev : GhMapRead (M := M) w F π)
    (edge : GhBinaryTest Z w R θ (fun x y => M.mem (π x) (π y))) :
    GhDiagram Z w R θ U F := by
  obtain ⟨l,r,co,split⟩ := gh_coordinates_split Z real
  obtain ⟨E,good,law⟩ := edge co.1 co.2.1
  refine ⟨en,E,good,?_⟩
  intro x xr a ar b br h
  have xf := fn0_of_function_l K ((real.2 _).mp xr)
  obtain ⟨rfl,rfl⟩ := gh_split_eq Z real.1 h (split x xf)
  exact (law x xf).trans (gh_map_edge ev (co.1.2.2 x xf) (co.2.1.2.2 x xf)).symm

include real ad dc th in
theorem gh_diagram_edge (diag : GhDiagram Z w R θ U F) (ev : GhMapRead (M := M) w F π) :
    GhBinaryTest Z w R θ (fun x y => M.mem (π x) (π y)) := by
  obtain ⟨l,r,co,split⟩ := gh_coordinates_split Z real
  obtain ⟨_,E,good,law⟩ := diag
  apply gh_pc_binary Z real ad dc th co
  refine ⟨E,good,?_⟩
  intro x xf
  have af := co.1.2.2 x xf
  have bf := co.2.1.2.2 x xf
  have inR u (uf : Fn0_d w w u) := (real.2 _).mpr (fn0_function_l K uf)
  exact (law x (inR _ xf) _ (inR _ af) _ (inR _ bf) (split x xf)).trans (gh_map_edge ev af bf)

include real ad dc th in
theorem gh_diagram_book (tr : M.TransitiveSet U) (diag : GhDiagram Z w R θ U F)
    (ev : GhMapRead (M := M) w F π) : GhBook Z w R θ π :=
  ⟨gh_map_down Z real tr diag.1 ev,gh_diagram_edge Z real ad dc th diag ev⟩

#print axioms gh_map_read
#print axioms gh_map_listed
#print axioms gh_map_down
#print axioms gh_map_edge
#print axioms gh_diagram_intro
#print axioms gh_diagram_edge
#print axioms gh_diagram_book
end UltimateL.Intro.RankMarker
