import UltimateL_WindowMaximality
import UltimateL_NamedWindow

/-! # Theorem 2.1 for both towers

For any model of ZFC, its supercompact cardinal δ, one of the two
stationary towers and a generic filter on that tower, construct the
actual full copy of the tower ultrapower in the given extension. The
maximality implication holds for every parameter and coded Π₂ matrix,
at the ultrapower's ω₁ and, for the full tower, at the original δ.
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


theorem admit_windows (d : M.Domain) (rich : Window.Rich CM d) :
    AdmitsCuts CM d := by
  apply HasInternalCuts.admits CM
  intro μ lim _
  obtain ⟨θ,mt,card,_,cof,T,rank,axioms⟩ := Window.Rich.cut CM rich μ lim.1
  exact ⟨θ,mt,WindowCard.of_cofinality card cof,T,rank,axioms⟩

variable (sc : SupercompactAt I δ)
include tower gen sc

/-- Both towers at once.  In the second clause the cardinal is
the old δ, not j δ; the map and both distinguished arguments are
constructed from the given generic.  Every value of i has a
witness in a genuine internal set-sized Mostowski collapse. -/
theorem theorem_2_1 :
    ∃ (e : FullMap M D) (i : FullMap N D) (w l d : N.Domain),
      (∀ x, Gval_d M P R P G x (e.map x)) ∧
      (∀ p, Ct_copy_d CM tower.graph gen e.map p (i.map p)) ∧
      Ft_image_d Z tower.graph gen ω w ∧ N.IsCardinalSuccessor IN l w ∧
      i.map d = e.map δ ∧
      (∀ (φ : Matrix) (p : N.Domain), MatrixDirectedBox CN φ l p →
        Maximality.Sat D φ (i.map p)) ∧
      (k = .full → ∀ (φ : Matrix) (p : N.Domain), MatrixDirectedBox CN φ d p →
        Maximality.Sat D φ (i.map p)) := by
  exact theorem_2_1_of_cuts CM tower gen (fun _ C => admit_windows C) sc

end UltimateL.TowerCopy
