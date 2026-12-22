import UltimateL_TowerCopy

/-!
# Theorem 2.1 for well-founded ground models with arbitrarily high inaccessibles

No countability, copy of the raw ultrapower, local agreement, or
restriction on the parameter is assumed. The extra high cuts are
available from arbitrarily large Woodin cardinals, as used later.
The two displayed clauses are stated for the coded Π₂ matrices of
Maximality, with the forcing box in the *whole* tower ultrapower.
-/
namespace UltimateL.TowerCopy
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Prelim UltimateL.Maximality UltimateL.Sealing UltimateL.CoveringInternal
open UltimateL.Intro

universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {ω δ V P R : M.Domain} {G : M.Domain → Prop} {k : Kind}
    (tower : Tower I k ω δ V P R)
    (gen : Generic_d M P R P G)
local_alias "N" => ft_structure_l Z tower.graph gen
local_alias "CN" => ft_models_zfc_l CM tower.omega tower.rank tower.carrier.refines
  tower.graph gen
local_alias "IN" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CN))
local_alias "D" => extension_l M Z P R P G

variable (wf : WellFounded M.mem) (high : UnboundedInaccessibles CM)
    (sc : SupercompactAt I δ)

include tower gen wf high sc

theorem delta_wf (i : FullMap N D) (full : k = .full)
    {φ : Matrix} {l p : N.Domain} (old : Gval_d M P R P G δ (i.map l))
    (box : MatrixDirectedBox CN φ l p) : Maximality.Sat D φ (i.map p) := by
  obtain ⟨d,im⟩ := ft_image_total_l Z tower.graph gen δ
  have cmp := Seed.ordinal_comparison CM tower gen wf i (v_ordinal_l I tower.rank) im
  obtain ⟨r,eq,ok⟩ := Seed.pointwise_box_at CM tower gen im (cmp.2 l old) box
  rw [←eq]
  exact full_map_maximality_wf CM wf high sc tower gen i r δ ok
    ⟨fun _ => .inl rfl,fun ct => by cases ct.symm.trans full⟩

/-- Both towers at once.  In the second clause the cardinal is
the old δ, not j δ; the map and both distinguished arguments are
constructed from the given generic.  Every value of i has a
witness in a genuine internal set-sized Mostowski collapse. -/
theorem theorem_2_1_wf :
    ∃ (e : FullMap M D) (i : FullMap N D) (w l d : N.Domain),
      (∀ x, Gval_d M P R P G x (e.map x)) ∧
      (∀ p, Ct_copy_d CM tower.graph gen e.map p (i.map p)) ∧
      Ft_image_d Z tower.graph gen ω w ∧ N.IsCardinalSuccessor IN l w ∧
      i.map d = e.map δ ∧
      (∀ (φ : Matrix) (p : N.Domain), MatrixDirectedBox CN φ l p →
        Maximality.Sat D φ (i.map p)) ∧
      (k = .full → ∀ (φ : Matrix) (p : N.Domain), MatrixDirectedBox CN φ d p →
        Maximality.Sat D φ (i.map p)) := by
  obtain ⟨b,hb⟩ := gen.inhabited
  obtain ⟨e,checks,ef,ei⟩ := check_map_l tower.order Z gen hb
  have ev x := (gval_check_map_l tower.order Z gen hb e checks x (e x)).mpr rfl
  obtain ⟨i,hi⟩ := canonical_copy CM tower gen e ei ef ev sc wf high
  obtain ⟨w,iw⟩ := ft_image_total_l Z tower.graph gen ω
  have ow := Seed.constant_ordinal CM tower gen (tower.omega.isOrdinal (ZF.modelsKP Z)) iw
  obtain ⟨l,hl,_⟩ := ZF.cardinalSuccessor_existsUnique (ZFC.models_zf_l CN) IN ow
  obtain ⟨d',id'⟩ := ft_image_total_l Z tower.graph gen δ
  obtain ⟨d,hd⟩ := (Seed.ordinal_comparison CM tower gen wf i (v_ordinal_l I tower.rank) id').1
  exact ⟨⟨e,ei,ef⟩,i,w,l,d,ev,hi,iw,hl,Gval_d.unique_l tower.order Z gen hd (ev δ),
    fun _ _ box => omega_one_wf CM wf high sc tower gen i iw hl box,
    fun full _ _ box => delta_wf CM tower gen wf high sc i full hd box⟩

end UltimateL.TowerCopy
