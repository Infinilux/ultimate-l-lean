import UltimateL_WoodinGHPatternColumn
import UltimateL_WoodinGHLevelBoundary

/-! Code all forbidden answers by a positive union. Index by an injection of the word space, without choosing any presentation for the family. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded Pmax InnerModel.Relative
variable {w R θ P I F E D G U X Y W H κ η A B x y d i j Λ : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (ok : M.IsOrdinal κ)
    (small : ∀ i, M.mem i κ → GhUnionClosed Z w R θ i)
    (bad : ¬ GhUnionClosed Z w R θ κ)

variable {f g h t u v a b c l k m n r s z V J₀ C L S T N Q o : M.Domain}
    (wk : M.mem w κ)
    (parts : ∀ i, M.mem i κ → ∀ A, GhIndexCell (M := M) R W i A → GhPresented Z w R θ A)
    (union : GhIndexUnion (M := M) R W κ A)

variable {α β : M.Domain → M.Domain} (coord : GhCoordinates (M := M) w α β)
    (np : Npair_d J w N) (zw : M.mem z w)
    (chart : GhPointwiseChart Z w R θ P D G)

set_predicate GhPairRelation / ghPairRelation_m (w R A B) in M using Z, J, Z.1 :=
  ⟪∀ x ∈ R, ∀ s ∈ R, ∀ r ∈ R, GhSplit(w,x,s,r) →
    (x ∈ B ↔ rd_entry0_sat_l(s,r,A))⟫

include real ad dc th np chart in
set_option maxHeartbeats 2600000 in
theorem gh_forbidden_pattern_levels (size : M.CardinalLessOrEqual J D κ)
    (avoid : GhAvoidRows Z w R D N G A) :
    ∃ B C, GhLevelUnion Z w R θ κ B ∧ Cm_d R B C ∧ GhPairRelation Z w R A C := by
  obtain ⟨F,inj⟩ := size
  obtain ⟨α,β,xy,sp⟩ := gh_coordinates_split Z real
  obtain ⟨z,_,zw⟩ := real.1.1.1
  obtainₛ V,un := ⟪κ ∪ R⟫
  obtainₛ W,_rel,read := ⟪i,x ∈ V | ∃ d ∈ D, rd_entry0_sat_l(d,i,F) ∧
    ∃ s ∈ R, ∃ r ∈ R, GhSplit(w,x,s,r) ∧ GhRowPattern(w,R,N,G,s,d,r)⟫ using J
  have eq i (ik : M.mem i κ) x (xr : M.mem x R) :
      Rd_entry_d i x W ↔ ∃ d, M.mem d D ∧ Rd_entry_d d i F ∧
        GhRowPattern Z w R N G (α x) d (β x) := by
    have xf := fn0_of_function_l K ((real.2 x).mp xr)
    refine (read i x).trans ?_
    rw [and_iff_right ((un _).mpr (.inl ik)),and_iff_right ((un _).mpr (.inr xr))]
    constructor
    · rintro ⟨d,dd,di,s,_,r,_,p,h⟩
      obtain ⟨rfl,rfl⟩ := gh_split_eq Z real.1 (sp x xf) p
      exact ⟨d,dd,di,h⟩
    rintro ⟨d,dd,di,h⟩
    exact ⟨d,dd,di,α x,(real.2 _).mpr (fn0_function_l K (xy.1.2.2 x xf)),
      β x,(real.2 _).mpr (fn0_function_l K (xy.2.1.2.2 x xf)),sp x xf,h⟩
  obtain ⟨B,law⟩ := gh_index_union Z R W κ
  obtainₛ C,cm := ⟪x ∈ R | x ∉ B⟫
  refine ⟨B,C,⟨W,?_,law⟩,cm,?_⟩
  · intro i ik Y cell
    apply gh_index_member Z real cell
    by_cases hit : ∃ d, M.mem d D ∧ Rd_entry_d d i F
    · obtain ⟨d,dd,di⟩ := hit
      apply gh_pc_congr Z (gh_pattern_column Z real ad dc th xy np zw chart dd)
      intro x xf
      rw [eq i ik x ((real.2 x).mpr (fn0_function_l K xf))]
      refine ⟨fun h => ⟨d,dd,di,h⟩,?_⟩
      rintro ⟨t,_,ti,h⟩
      obtain rfl := inj.2 d t i di ti
      exact h
    apply gh_pc_congr Z (gh_pc_not Z real ad dc th (gh_pc_universe Z real ad dc th))
    intro x xf
    refine ⟨fun f => (f trivial).elim,fun ix _ => ?_⟩
    obtain ⟨d,dd,di,_⟩ := (eq i ik x ((real.2 _).mpr (fn0_function_l K xf))).mp ix
    exact hit ⟨d,dd,di⟩
  intro x xr s sr r rr p
  obtain ⟨rfl,rfl⟩ := gh_split_eq Z real.1 (sp x (fn0_of_function_l K ((real.2 x).mp xr))) p
  rw [cm,law,and_iff_right xr,and_iff_right xr,avoid _ _,and_iff_right sr,and_iff_right rr]
  constructor
  · intro none d dd h
    obtain ⟨i,ik,di⟩ := inj.1.2.2 d dd
    exact none ⟨i,ik,(eq i ik x xr).mpr ⟨d,dd,di,h⟩⟩
  rintro miss ⟨i,ik,ix⟩
  obtain ⟨d,dd,_,h⟩ := (eq i ik x xr).mp ix
  exact miss d dd h

#print axioms gh_forbidden_pattern_levels
end UltimateL.Intro.RankMarker
