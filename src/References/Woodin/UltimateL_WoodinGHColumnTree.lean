import UltimateL_WoodinGHColumnSemantics
import UltimateL_WoodinGHNormalize

/-! A homogeneous incidence presentation yields a tree of uniform choices for missing columns. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded
variable {w R X Y D U A B C L P Q G H T W N F S f g a b c n i j r x y z η θ : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
open Pmax
variable (np : Npair_d J w N) (zero : ∀ i, ¬ M.mem i z) (zw : M.mem z w)
    (resp : GhResponses (M := M) w R L) (chart : M.IsSetFunction J G)
variable {s v k d p t e o : M.Domain}

variable {l m : M.Domain → M.Domain}
    (coord : GhCoordinates (M := M) w l m)
    (spl : ∀ x, Fn0_d w w x → GhSplit Z w x (l x) (m x))
    (read : GhAcceptedSet (M := M) w R P F Y)
    (code : GhIncidence Z w R D G Y)

variable {I E : M.Domain} (th : Theta J R θ) (pt : M.mem P θ)
    (index : Fseq_space_d J w w I)
    (pres : GhPresentation (M := M) w P I F)

include real ad dc np read code th pt index pres in
set_option maxHeartbeats 2200000 in
theorem gh_column_tree (avoids : GhAvoidRows Z w R D N G A) : GhTreePairs Z w R A := by
  obtain ⟨l,m,coord,spl⟩ := gh_coordinates_split Z real
  obtain ⟨z,_,zw⟩ := real.1.1.1
  have op : GhPointclass Z w R θ (GhAccept (M := M) w P F) :=
    ⟨Y,⟨P,pt,I,F,index,pres,read⟩,fun x xf =>
      (read x).trans (and_iff_right ((real.2 x).mpr (fn0_function_l K xf)))⟩
  obtain ⟨B,yes,law⟩ := gh_column_gap Z real ad dc th np zw coord
    (test := GhAccept (M := M) w P) (F := F) op
  obtain ⟨p,Q,_,H,T',_,_,small,_,pair,space,_,_,_,_,proj⟩ := gh_denormalize Z real ad dc th yes
  refine ⟨p,Q,H,T',th.1.mem small,pair,space,?_⟩
  intro x xr s sr r rr h
  have xf := fn0_of_function_l K ((real.2 x).mp xr)
  obtain ⟨rfl,rfl⟩ := gh_split_eq Z real.1 (spl x xf) h
  rw [proj x xf,law x xf,avoids _ _,and_iff_right sr,and_iff_right rr]
  exact gh_column_semantics Z real zw coord spl read code

#print axioms gh_column_tree
end UltimateL.Intro.RankMarker
