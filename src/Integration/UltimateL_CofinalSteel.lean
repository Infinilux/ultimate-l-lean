import UltimateL_CofinalGrounded
import UltimateL_OriginalFinalInference

/-! # The countable tower uses the same representations as the Γ comparison -/
namespace UltimateL.Sealing
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro UltimateL.Sealing.Measure
universe u v

/-- Recover the reverse inclusion using only the production part of the
tower clause. The ground soundness theorem works for nonstandard ω. -/
theorem steel_inclusion_of_cofinal (c : Context.{u}) (s : Window c)
    (a : CountablePresentation c.C s.order s.generic) {R Γ : c.M.Domain}
    (real : Baire_d (pairs c.C) c.w R) (good : TopGamma (M := c.M) c.w R Γ)
    (h : ∀ floor, c.M.IsOrdinal floor → CofinalGrounded a.e c.w floor (a.i.map (a.j R))) :
    SteelInclusion c.C s.order s.generic a (w := c.w) R Γ := by
  let o := ct_order_l (ZFC.models_zf_l c.C) s.carrier s.order
  have eq := (copy_omega c.C s.order s.generic c.omega c.woodin s.rank s.carrier a).1
  refine steel_of_homogeneity c.C s.order s.generic c.omega c.woodin s.rank s.carrier a good
    (sound_of_countable_base_hit c.C c.count real) ?_
  intro A sub ub
  apply enough c.C s.order s.generic s.carrier a
  intro T
  apply (normalized_iff_represents c.C s.order s.generic c.omega s.rank s.carrier a).mpr
  exact represents_of_cofinalGrounded c.C o s.generic a.e a.ground c.omega h sub (eq ▸ ub)
    (a.e.map T)

/-- For the countable Steel test, the local homogeneity theorem is
needed only in the tower extensions and only at their measurable
cardinals. The quantification over Γ and all recovery are discharged. -/
theorem countableTowerSteel_of_tree_homogeneity
    (produce : ∀ (c : Context.{u}) (s : Window c)
      (a : CountablePresentation c.C s.order s.generic) (R : c.M.Domain),
      Baire_d (pairs c.C) c.w R →
      let Z := ZFC.models_zf_l c.C
      let D := extension_l c.M Z s.P s.U s.P s.J
      let ZD := preserves_zf_l (ct_order_l Z s.carrier s.order) Z s.generic
      ∀ A, D.MemberSubset A (a.i.map (a.j R)) →
        TreeBaire ZD (a.e.map c.w) (a.i.map (a.j R)) A →
          ∀ κ, Measurable_d (kp_pair_l (ZF.modelsKP ZD)) κ →
            Word.Homogeneous (M := D) (a.e.map c.w) (a.i.map (a.j R)) A κ) :
    CountableTowerSteel.{u} := by
  intro c s a R Γ real good
  let o := ct_order_l (ZFC.models_zf_l c.C) s.carrier s.order
  have eq := (copy_omega c.C s.order s.generic c.omega c.woodin s.rank s.carrier a).1
  have r := countable_reals c.C s.order s.generic c.omega c.woodin s.rank s.carrier a real
  have h := (grounded_sound_iff_measurable_homogeneity c.C o s.generic a.e a.ground
    c.omega c.pc c.count (R := a.i.map (a.j R)) (eq ▸ r)).mpr (produce c s a R real)
  exact steel_inclusion_of_cofinal c s a real good fun floor ofl => (h floor ofl).1

/-- The countable Steel test is redundant in the grounded comparison. -/
theorem GroundedMatchInputs.countableTowerSteel (H : GroundedMatchInputs.{u}) :
    CountableTowerSteel.{u} := by
  intro c s a R Γ real good
  have eq := (copy_omega c.C s.order s.generic c.omega c.woodin s.rank s.carrier a).1
  have r := countable_reals c.C s.order s.generic c.omega c.woodin s.rank s.carrier a real
  exact steel_inclusion_of_cofinal c s a real good fun floor ofl =>
    (H.tower c s a (a.i.map (a.j R)) (eq ▸ r) floor ofl).1

/-- Corollaries 3.8 and 3.9 with the separate countable Steel hypothesis discharged. -/
theorem GroundedMatchInputs.cor38_and_cor39_of_woodin (H : GroundedMatchInputs.{0})
    (woodin49 : Derives ZFC WeakCollapse.weakSentence) (woodin44 : WoodinChoice) :
    Cor38 ∧ (∀ M : Structure.{v}, ¬ Candidate M) ∧
      (Consistent conjectureTheory →
        ¬ ∃ χ : UnarySchema 1, ProvesCandidate conjectureTheory χ) :=
  H.cor38_and_cor39 H.countableTowerSteel woodin49 woodin44

end UltimateL.Sealing
