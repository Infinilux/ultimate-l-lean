import UltimateL_WoodinGHHodComparison

/-! A κ-complete HOD ultrafilter above Θ concentrates every OD
family of rows on a signed degree times the reals. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Intro.Wadge UltimateL.Intro.Remark44.Bounded
local_alias "H" => hod_model_l Z
local_alias "W" => ZFC.models_zf_l (hod_zfc Z)
local_alias "I" => kp_pair_l (ZF.modelsKP W)

variable {R P Y A : M.Domain} {κ U θ : H.Domain}
  (ord : H.IsOrdinal κ) (ultra : Maximal_d (ℳ := H) κ U) (cc : Ed_complete_d κ κ U)
  (th : Theta J R θ.val) (tk : H.mem θ κ)

set_option maxHeartbeats 1200000 in
include ord ultra cc th tk in
theorem gh_hod_concentration {b : Basis M} (basis : b.Valid Z R) (od : GhODB b)
    (minimum : GhDegreeMinimum Z R b.T) (yo : Od_d Y) (ay : M.mem A Y)
    (cover : ∀ B C, M.mem B Y → M.mem C Y → GhSignedReducible Z R b.T B C)
    (po : Od_d P) :
    ∃ i : H.Domain, H.mem i κ ∧ ∃ S : H.Domain, H.mem S U ∧
      ∀ j : H.Domain, H.mem j S → GhSameRow (M := M) Y R P i.val j.val := by
  let e := ghHodIncl Z
  have ro := gh_baire_od Z basis.reals
  obtain ⟨E,er⟩ := gh_same_relation Z ro yo po κ
  obtain ⟨T,tr⟩ := gh_cone_relation Z ro yo po od κ
  apply Classical.byContradiction
  intro no
  have small : GhSmallRows (M := H) κ U E := by
    intro i ik V vu eq
    exact no ⟨i,ik,V,vu,fun j jv => ((er i j).mp (eq j jv)).2.2⟩
  have refl i (ik : H.mem i κ) := (er i i).mpr ⟨ik,ik,fun _ _ _ _ => Iff.rfl⟩
  have sym i j (ik : H.mem i κ) (jk : H.mem j κ) (ij : Rd_entry_d i j E) :=
    (er j i).mpr ⟨jk,ik,fun B by' y yr => (((er i j).mp ij).2.2 B by' y yr).symm⟩
  have trans i j k (ik : H.mem i κ) (_ : H.mem j κ) (kk : H.mem k κ)
      (ij : Rd_entry_d i j E) (jk : Rd_entry_d j k E) :=
    (er i k).mpr ⟨ik,kk,fun B by' y yr => (((er i j).mp ij).2.2 B by' y yr).trans
      (((er j k).mp jk).2.2 B by' y yr)⟩
  have total i j (ik : H.mem i κ) (jk : H.mem j κ) : Rd_entry_d i j T ∨ Rd_entry_d j i T :=
    (gh_cone_comparable Z b minimum Y P i.val j.val).imp
      (fun h => (tr i j).mpr ⟨ik,jk,h⟩) (fun h => (tr j i).mpr ⟨jk,ik,h⟩)
  obtain ⟨x,_,g,gf,bound,inj⟩ := gh_bounded_classes W ord ultra cc small refl sym trans total tk
  have up := image_function_l (hEN := Z.1) (hPN := KP.exists_pair K) e.map e.inj e.full
    (fn0_function_l (ZF.modelsKP W) gf)
  have fn : Fn0_d θ.val κ.val g.val := fn0_of_function_l K up
  have hit (l j : H.Domain) := image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1 l j g
  apply gh_no_bounded_classes Z basis cover th ay fn (i := x.val) (P := P)
  · intro l j lj
    obtain ⟨l',_,rfl⟩ := (e.full θ l).mp (fn.bound_l lj).1
    obtain ⟨j',_,rfl⟩ := (e.full κ j).mp (fn.bound_l lj).2
    exact ((tr x j').mp (bound l' j' ((hit l' j').mpr lj))).2.2
  · intro l m j k lj mk same
    obtain ⟨l',_,rfl⟩ := (e.full θ l).mp (fn.bound_l lj).1
    obtain ⟨m',_,rfl⟩ := (e.full θ m).mp (fn.bound_l mk).1
    obtain ⟨j',jk,rfl⟩ := (e.full κ j).mp (fn.bound_l lj).2
    obtain ⟨k',kk,rfl⟩ := (e.full κ k).mp (fn.bound_l mk).2
    exact congrArg e.map (inj l' m' j' k' ((hit l' j').mpr lj) ((hit m' k').mpr mk)
      ((er j' k').mpr ⟨jk,kk,same⟩))

#print axioms gh_hod_concentration
end UltimateL.Intro.RankMarker
