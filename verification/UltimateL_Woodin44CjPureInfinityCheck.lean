import UltimateL_Woodin44Item23OriginalReturn
import UltimateL_WoodinGHInfinitaryPure

/-! Optional cross-branch verification. The second import is the actual
references theorem's definition, not a copied axiom or a new hypothesis
on Q. This file can be replayed in the combined exact source closure. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal
open UltimateL.Intro UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)

include Z
theorem gh_cj_from_existing_pure_infinity {R B : M.Domain}
    (source : GhLocalInfinityBorel Z R B) : GhCjInfinityBorel Z R B := by
  obtain ⟨τ,P,ot,pt,read⟩ := source
  let φ : Formula 1 2 := ghPureBooleanHit_m (.bound 0) (.bound 1)
  have closed : φ.FreeClosed := ghPureBooleanHit_m_freeClosed _ _ rfl rfl
  refine ⟨τ,P,ot,pt,φ,closed,?_⟩
  intro u ur
  have one (T : M.Domain) (s : Seed (M:=M) P u T) :
      let V := relativeModel Z T
      let p : V.Domain := ⟨P,s.contains_left Z⟩
      let r : V.Domain := ⟨u,s.contains_right Z⟩
      Formula.satisfies (⟨Fin.cases p (fun _ => r), fun _ => p⟩ : Env V 2) φ ↔ M.mem u B := by
    let V := relativeModel Z T
    let W := la_model_zf_l T Z s.transitive
    let p : V.Domain := ⟨P,s.contains_left Z⟩
    let r : V.Domain := ⟨u,s.contains_right Z⟩
    let ρ : Env V 2 := ⟨Fin.cases p (fun _ => r),fun _ => p⟩
    exact (ghPureBooleanHit_sat_l W ρ (.bound 0) (.bound 1)).trans (read u ur T s).symm
  constructor
  · rintro ⟨T,s,h⟩
    exact (one T s).mp h
  · intro b
    obtain ⟨T,s⟩ := seed_exists Z P u
    exact ⟨T,s,(one T s).mpr b⟩

theorem gh_cj_original_adplus_quotient {w R Q : M.Domain}
    (r : Baire_d (kp_pair_l (ZF.modelsKP Z)) w R) (ad : AD_d (kp_pair_l (ZF.modelsKP Z)))
    (dc : Dc_d (kp_pair_l (ZF.modelsKP Z)) w) (eqv : Qt_equiv_d R Q)
    (ib : ∀ B, M.MemberSubset B R → GhLocalInfinityBorel Z R B) :
    GhProfileQuotientDichotomy Z R Q :=
  gh_cj_ADplus_fixed_equivalence Z r ad dc eqv (fun B s => gh_cj_from_existing_pure_infinity Z (ib B s))

#print axioms gh_cj_from_existing_pure_infinity
#print axioms gh_cj_original_adplus_quotient
end UltimateL.Intro.RankMarker
