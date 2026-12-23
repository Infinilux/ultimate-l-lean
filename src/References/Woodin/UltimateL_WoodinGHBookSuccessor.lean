import UltimateL_WoodinGHBookAdjoin

/-! The old domain itself is a depth-one value. This is the first half of a relative Jensen successor. -/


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

include real ad dc th in
theorem gh_value_domain (en : GhBookOnto (M := M) R U F) (ev : GhMapRead (M := M) w F π) :
    GhBookValue Z w R θ π 1 (fun _ => U) := by
  rw [GhBookValue]
  intro α na p test
  apply gh_pc_congr Z (gh_book_some Z real ad dc th (π := π) (p := p) test)
  exact fun _ _ => exists_congr fun _ => and_congr (gh_map_listed Z real en ev) Iff.rfl

include real ad dc th book in
theorem gh_adjoin_choice (va : GhBookValue Z w R θ π n (fun _ => T))
    (adj : GhAdjoin Z w R d T F G) (ev : GhMapRead (M := M) w F π)
    (get : GhMapRead (M := M) w G τ) : GhBookChoice Z w R θ π n τ := by
  obtain ⟨l,r,co,split⟩ := gh_coordinates_split Z real
  have tag := gh_pc_const Z real ad dc th (gh_book_true Z real ad dc th book) co.1 d
  have old := gh_value_lift Z real ad dc th book (gh_value_read Z π co.2.1) (Nat.zero_le n)
  apply gh_choice_switch Z real ad dc th tag (gh_choice_value Z real va) (gh_choice_value Z real old)
  · intro x xf h
    have xr := (real.2 _).mpr (fn0_function_l K xf)
    exact ((get x xf _).mp ((adj.2 x T).mpr ⟨xr,_,_,split x xf,.inl ⟨h,rfl⟩⟩)).symm
  · intro x xf h
    have xr := (real.2 _).mpr (fn0_function_l K xf)
    exact ((get x xf _).mp ((adj.2 x _).mpr ⟨xr,_,_,split x xf,
      .inr ⟨h,(ev _ (co.2.1.2.2 x xf) _).mpr rfl⟩⟩)).symm

include real ad dc th in
theorem gh_adjoin_diagram (tr : M.TransitiveSet U) (diag : GhDiagram Z w R θ U F)
    (dr : M.mem d R) (succ : M.SuccessorOf V U) (adj : GhAdjoin Z w R d U F G) :
    GhDiagram Z w R θ V G := by
  have un y : M.mem y V ↔ M.mem y U ∨ y = U := (succ y).trans
    (or_congr Iff.rfl ⟨Z.1.eq_of_same_members y U,fun e => e ▸ fun _ => Iff.rfl⟩)
  have en := gh_adjoin_onto Z real dr diag.1 un adj
  obtain ⟨π,ev⟩ := gh_map_read Z real diag.1.1
  obtain ⟨τ,get⟩ := gh_map_read Z real en.1
  have old := gh_diagram_book Z real ad dc th tr diag ev
  have val := gh_value_domain Z real ad dc th diag.1 ev
  have new := gh_adjoin_choice Z real ad dc th old val adj ev get
  exact gh_diagram_intro Z real en get (gh_choice_member Z real ad dc th old new new)

include real ad dc th in
theorem gh_successor_diagram (tr : M.TransitiveSet U) (diag : GhDiagram Z w R θ U F)
    (dr : M.mem d R) (succ : M.SuccessorOf V U) :
    ∃ G, GhAdjoin Z w R d U F G ∧ GhDiagram Z w R θ V G := by
  have un y : M.mem y V ↔ M.mem y U ∨ y = U := (succ y).trans
    (or_congr Iff.rfl ⟨Z.1.eq_of_same_members y U,fun e => e ▸ fun _ => Iff.rfl⟩)
  obtain ⟨G,_,adj⟩ := gh_adjoin_exists Z real diag.1.1 un d
  exact ⟨G,adj,gh_adjoin_diagram Z real ad dc th tr diag dr succ adj⟩

#print axioms gh_value_domain
#print axioms gh_adjoin_choice
#print axioms gh_adjoin_diagram
#print axioms gh_successor_diagram
end UltimateL.Intro.RankMarker
