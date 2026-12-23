import UltimateL_WoodinGHHullReflect

/-! Each bounded matrix yields an object-language instance of the witness
reflection scheme. The high witness need not belong to any Jensen segment. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative

variable {S κ B C T F X Y a b w : M.Domain}
local_alias "P₀" => ZF.models_kpi_l Z

open Pmax
variable {D E H R U V L G P Q Y' o p q t f g h i j k l s u v x y z F' μ : M.Domain}

variable {A Z' c d n m N W r α θ : M.Domain} (hw : M.IsOmega w) (dc : Dc_d J w)

variable (φ : BinarySchema 1)

set_option maxHeartbeats 4600000 in
set_predicate GhHullScheme / ghHullScheme_m () bound in M using Z, Z.1, J, K, φ :=
  ⟪∀ w R κ D a S U, baire_sat_l(w,R) → dc_sat_l(w) → w ∈ κ →
    Formula.satisfies_isRegularCardinal_iff(κ) → pair_sat_l(a,D,R) → tc_sat_l(a,S) →
    Relative.ja_value_sat_l(S,κ,U) → ∀ p q T f V g, Kc_cover_d(w,T,f,p) → Kc_cover_d(w,V,g,q) →
      ((∃ t, binary_pred_anchor_l(constₛ(1,q),p,t,q)) ↔
        ∃ t ∈ U, binary_pred_anchor_l(constₛ(1,q),p,t,q))⟫

noncomputable def ghHullSchemeSentence : Sentence :=
  Sentence.ofFormula (ghHullScheme_m φ) (ghHullScheme_m_freeClosed φ)

variable (ψ : Formula 1 3) (cl : ψ.FreeClosed) (dl : ψ.IsDelta0)
local_alias "Pat" => (⟨Definitional.ClosedFormula.of_open ψ cl⟩ : BinarySchema 1)

include dl in
set_option maxHeartbeats 3000000 in
theorem gh_hull_scheme_derivation : Derives ZF (ghHullSchemeSentence Pat) := by
  apply FirstOrderSemantics.complete_l (complete_ext .extensionality)
  intro M W f
  apply (ghHullScheme_sat_l W Pat (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro w R κ D a S U real dc wk reg pair tc lev p q T h V g ph qh
  have seed : Seed (M:=M) D R S := ⟨a,pair,tc⟩
  exact gh_hull_cut_iff W ψ cl dl real dc wk reg seed ⟨reg.isCardinal.1,lev⟩
    ⟨T,h,ph⟩ ⟨V,g,qh⟩

#print axioms gh_hull_scheme_derivation
end UltimateL.Intro.RankMarker
