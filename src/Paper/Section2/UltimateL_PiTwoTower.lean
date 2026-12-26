import UltimateL_PiTwoForcing
import UltimateL_PiTwoNormal

/-! Both-tower version of Theorem 2.1 for the literal formula syntax.
The normalizer is explicitly a premise in the intermediate assembly theorem.
The final entry point must discharge it with a separately checked normalizer. -/

namespace UltimateL.TowerCopy
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Prelim UltimateL.Maximality UltimateL.Sealing UltimateL.CoveringInternal
open UltimateL.Intro UltimateL.PiTwoForcing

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



/-- Normalization interface, uniform in the model, not dependent on a
chosen tower, parameter, forcing or generic. Its universe is the same
as the tower models for each individual instantiation. -/
def PiTwoNormalization : Prop :=
  ∀ (χ : Formula 1 1), χ.FreeClosed → χ.IsPi2 → ∃ φ : Matrix,
    ∀ (S : Structure.{u}), S.Models ZF → ∀ ξ : Env S 1,
      Formula.satisfies ξ χ ↔ Formula.satisfies ξ (piCode φ)

/-- The witnesses and the two closure cardinals are exactly those of the
matrix theorem. Only its two quantified formula clauses have changed. -/
def LiteralTheorem21 : Prop :=
  ∃ (e : FullMap M D) (i : FullMap N D) (w l d : N.Domain),
    (∀ x, Gval_d M P R P G x (e.map x)) ∧
    (∀ p, Ct_copy_d CM tower.graph gen e.map p (i.map p)) ∧
    Ft_image_d Z tower.graph gen ω w ∧ N.IsCardinalSuccessor IN l w ∧
    i.map d = e.map δ ∧
    (∀ (χ : Formula 1 1), χ.FreeClosed → χ.IsPi2 → ∀ p : N.Domain,
      FormulaDirectedBox CN χ l p → Formula.satisfies (env D (i.map p)) χ) ∧
    (k = .full → ∀ (χ : Formula 1 1), χ.FreeClosed → χ.IsPi2 →
      ∀ p : N.Domain, FormulaDirectedBox CN χ d p →
        Formula.satisfies (env D (i.map p)) χ)

/-- Assembly; not an unconditional normal-form theorem. -/
theorem theorem_2_1_of_normalization
    (sc : SupercompactAt I δ) (normalize : PiTwoNormalization.{u}) :
    LiteralTheorem21 CM tower gen := by
  obtain ⟨e,i,w,l,d,hg,hc,hw,hl,hd,atL,atD⟩ := theorem_2_1 CM tower gen sc
  refine ⟨e,i,w,l,d,hg,hc,hw,hl,hd,?_,?_⟩
  · intro χ closed pi p box
    obtain ⟨φ,equiv⟩ := normalize χ closed pi
    have h := atL φ p ((formula_box_iff_matrix CN χ closed φ equiv l p).mp box)
    exact (equiv D (preserves_zf_l tower.order Z gen) (env D (i.map p))).mpr h
  · intro full χ closed pi p box
    obtain ⟨φ,equiv⟩ := normalize χ closed pi
    have h := atD full φ p ((formula_box_iff_matrix CN χ closed φ equiv d p).mp box)
    exact (equiv D (preserves_zf_l tower.order Z gen) (env D (i.map p))).mpr h

/-- Theorem 2.1 for either stationary tower and every syntactic Π₂
formula with a single set parameter, without a normalization premise. -/
theorem theorem_2_1_piTwo (sc : SupercompactAt I δ) :
    LiteralTheorem21 CM tower gen :=
  theorem_2_1_of_normalization CM tower gen sc UltimateL.PiTwo.normal_form

#print axioms theorem_2_1_piTwo
end UltimateL.TowerCopy
