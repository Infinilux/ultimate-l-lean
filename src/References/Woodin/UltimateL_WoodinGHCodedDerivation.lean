import UltimateL_WoodinGHCodedTransfer
import UltimateL_WoodinGHCodingDerivation

/-! An object consequence of bounded coding. L(S) contains the actual
power set of every ordinal onto which it supplies a real norm, provided
it contains the real set. Determinacy is needed only in the ambient model. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open InnerModel.Relative

include Z in
theorem gh_relative_power_ad {S ω R θ F : M.Domain}
    (real : Baire_d J ω R) (ad : AD_d J) (tr : M.TransitiveSet S)
    (rr : La_d S R) (fr : La_d S F) (ord : M.IsOrdinal θ)
    (fn : ∀ x i j, Rd_entry_d (M := M) x i F → Rd_entry_d x j F → i = j)
    (surj : ∀ i, M.mem i θ → ∃ x, M.mem x R ∧ Rd_entry_d x i F) :
    ∃ P, M.IsPowerSetOf P θ ∧ La_d S P := by
  let L := la_model_l S (ZF.models_kpi_l Z)
  let B : L.Models ZF := la_model_zf_l S Z tr
  let k := ZF.modelsKP B
  let e : FullMap L M :=
    ⟨Subtype.val,fun _ _ => Subtype.ext,la_full_l S (ZF.models_kpi_l Z) tr⟩
  let w : L.Domain := ⟨ω,la_ordinal_l S (ZF.models_kpi_l Z) tr (real.1.isOrdinal K)⟩
  let r : L.Domain := ⟨R,rr⟩
  let f : L.Domain := ⟨F,fr⟩
  let t : L.Domain := ⟨θ,la_ordinal_l S (ZF.models_kpi_l Z) tr ord⟩
  obtain ⟨id,inj,_⟩ := ZF.exists_identityBijection B (kp_pair_l k) t
  obtain ⟨P,_,pow⟩ := gh_coded_powerset_ad Z k e (w := w) (R := r) (F := f)
    (θ := t) real ad ord fn surj inj
  exact ⟨P.val,pow,P.property⟩

set_predicate GhRelativePower / ghRelativePower_m () bound in M using Z.1, J, K :=
  ⟪∀ S w R θ F, baire_sat_l(w,R) → Formula.satisfies_isTransitive_iff(S) →
    la_sat_l(S,R) → la_sat_l(S,F) → KP.ord0_sat_l(θ) →
    (∀ x i j, rd_entry0_sat_l(x,i,F) → rd_entry0_sat_l(x,j,F) → GhEqual(i,j)) →
    (∀ i ∈ θ, ∃ x ∈ R, rd_entry0_sat_l(x,i,F)) →
    ∃ P, Formula.satisfies_isPowerSet_iff(P,θ) ∧ la_sat_l(S,P)⟫

noncomputable def ghRelativePowerSentence : Sentence :=
  Sentence.ofFormula ghRelativePower_m ghRelativePower_m_freeClosed

theorem gh_relative_power_derivation : Derives ZFAD ghRelativePowerSentence := by
  apply FirstOrderSemantics.complete_l (complete_ext (.zf .extensionality))
  intro V C
  have D : V.Models ZF := ⟨C.1,fun s hs => C.2 s (.zf hs)⟩
  have ad := (ad_axiom_sat_l (ZF.modelsKP D)).mp (C.2 _ .ad)
  intro f
  apply (ghRelativePower_sat_l D (⟨Fin.elim0,f⟩ : Env V 0)).mpr
  intro S w R θ F real tr rr fr ord fn surj
  exact gh_relative_power_ad D real ad tr rr fr ord fn surj

#print axioms gh_relative_power_ad
#print axioms gh_relative_power_derivation
end UltimateL.Intro.RankMarker
