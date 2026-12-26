import UBBooleanOrdinalLocal
import UBScaleGhTraceComplete

namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Internal LargeCardinal Descriptive Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Intro UltimateL.Sealing UltimateL.Intro.WeakCollapse UltimateL.Intro.RankMarker UltimateL.Intro.Wadge
variable {V : Structure.{0}} (C : V.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

/-- The actual common trace produces the full local infinity-Borel
clause of AD+ for a principal UB seed. The code and its reader
belong to the principal seed model, not merely the outer trace. -/
theorem gh_trace_local_infinity_borel {w R Γ A S T : V.Domain}
    (count : ∃ f : Nat → V.Domain, Function.Surjective f) (pc : Wd_proper_d (pairs C))
    (real : Baire_d J w R) (top : TopGamma (M:=V) w R Γ) (tr : Trace (M:=V) R Γ)
    (sub : V.MemberSubset A R) (ub : UniversalBaire (M:=V) w R A)
    (small : Seed (M:=V) A R S) (big : Seed (M:=V) Γ R T) :
    let L := relativeModel Z S
    let W := la_model_zf_l S Z small.transitive
    ∀ B, L.MemberSubset B (small.real Z) →
      ∃ τ c, L.IsOrdinal τ ∧ L.MemberSubset c τ ∧
        ((∀ x, L.mem x (small.real Z) → ∀ U (seed : Seed (M:=L) c x U),
          (L.mem x B ↔ LocalRootRead W seed)) ∨
         (∀ x, L.mem x (small.real Z) → ∀ U (seed : Seed (M:=L) c x U),
          (L.mem x B ↔ LocalRankRead W seed))) := by
  intro L W B br
  let D := relativeModel Z T
  let WD := la_model_zf_l T Z big.transitive
  obtain ⟨ad,e,same,rr,cover⟩ := gh_trace_common_ad_scale_cover_l C count pc real top tr sub ub small big
  let iL := la_inner_l Z small.transitive
  let iD := la_inner_l Z big.transitive
  have eInn : Im_d e.map := by
    refine ⟨e.inj,e.full,?_⟩
    intro a oa
    have voa := (KP.kp_ord_image_l (ZF.modelsKP WD) (ZF.modelsKP Z)
      Subtype.val iD.inj iD.full).mp oa
    obtain ⟨b,eq⟩ := iL.ord a.val voa
    exact ⟨b,Subtype.ext ((same b).trans eq)⟩
  obtain ⟨v,Λ,Y,F,U,dr,oΛ,pair,fs,tree,law⟩ := cover B br
  obtain ⟨n,nr⟩ := Wadge.reflect_reals WD W eInn (rr.symm ▸ dr)
  have en := KP.kp_omega_image_eq_l (ZF.modelsKP W) (ZF.modelsKP WD) e.map e.inj e.full nr.1 dr.1
  have upper : Baire_d (kp_pair_l (ZF.modelsKP WD)) (e.map n) (e.map (small.real Z)) :=
    en.symm ▸ rr.symm ▸ dr
  have adD := (ad_axiom_sat_l (ZF.modelsKP WD)).mp ad
  obtain ⟨θ,th⟩ := theta_exists W (small.real Z)
  exact local_infinity_borel_of_ordinal_suslin WD W e eInn nr th upper adD br oΛ
    (en.symm ▸ pair) (en.symm ▸ fs) tree
    (fun x _ => en.symm ▸ law x)

#print axioms gh_trace_local_infinity_borel
end UltimateL.HODSeat.UBScaleSource
