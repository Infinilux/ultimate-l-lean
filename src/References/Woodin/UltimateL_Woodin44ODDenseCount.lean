import UltimateL_Woodin44ODCodedGeneric
import UltimateL_Woodin44NativeClassQuotient
import UltimateL_WoodinGHLarsonThinPowersets
import YesMetaZFC.SetTheory.Card.CountablePair

/-! Actual external (in the ambient AD model) countability of the
entire *local* powerset of the product forcing. No outside-world
countability, no enumeration of the proper-class HOD, and no countability
of a forcing extension's dense families is assumed. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive
open UltimateL.Sealing YesMetaZFC.Model.Forcing.Internal
variable {M L : Structure.{0}} (Z : M.Models ZF) (CL : L.Models ZFC)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "W" => ZFC.models_zf_l CL
local_alias "I" => kp_pair_l (ZF.modelsKP W)

include Z CL
/-- The actual graph of a local set's injection into ordinals stays
an injection into that same ordinal in the larger universe. -/
theorem gh_cj_local_wellordered (e : FullMap L M) (A : L.Domain) :
    ∃ α, M.IsOrdinal α ∧ M.CardinalLessOrEqual J (e.map A) α := by
  obtain ⟨α,oc,j,bij⟩ := ZFC.cardinal_rep_l I CL A
  obtain ⟨f,inv⟩ := ZF.exists_inverseBijection W I bij
  exact ⟨e.map α,(image_ordinal_kp_iff_l e.map e.inj e.full (ZF.modelsKP W) K).mp oc.1,
    e.map f,KP.kp_injection_image_l (ZF.modelsKP W) K e.map e.inj e.full inv.1⟩

/-- X consists of local reals, P is the *actual* local power set of X,
I₀ the precise local set of minimum ordinal codes for OD[p] conditions,
U=I₀×I₀ and D the full local power set of U. All are counted inside
the original AD+DC universe, so in particular its HOD[p] product dense
subsets belong to a single native countable set. -/
theorem gh_vopenka_countable_product_denses
    (e : FullMap L M) {w R : M.Domain} (real : Baire_d J w R)
    (ad : AD_d J) (dc : Dc_d J w) {X p I₀ : L.Domain}
    (xr : M.MemberSubset (e.map X) R) (codes : GhCjCodePool W p X I₀) :
    ∃ U D, L.IsCartesianProduct I U I₀ I₀ ∧ L.IsPowerSetOf D U ∧
      M.CardinalLessOrEqual J (e.map X) w ∧ M.CardinalLessOrEqual J (e.map I₀) w ∧
      M.CardinalLessOrEqual J (e.map U) w ∧ M.CardinalLessOrEqual J (e.map D) w := by
  have small T α oa tw tr := gh_larson_AD_wellorderable_real_codes_countable Z (X:=T) (α:=α) real ad dc oa tw tr
  have imageSub {A B : L.Domain} (s : L.MemberSubset A B) : M.MemberSubset (e.map A) (e.map B) := by
    intro y ya
    obtain ⟨z,za,rfl⟩ := (e.full A y).mp ya
    exact e.mem.mpr (s z za)
  have imagePower {A P : L.Domain} (pow : L.IsPowerSetOf P A) :
      ∀ q, M.mem q (e.map P) → M.MemberSubset q (e.map A) := by
    intro q qp
    obtain ⟨a,ap,rfl⟩ := (e.full P q).mp qp
    exact imageSub ((pow a).mp ap)
  obtain ⟨α,oa,xo⟩ := gh_cj_local_wellordered Z CL e X
  have xsmall := small (e.map X) α oa xo (ZF.exists_inclusionInjection Z J xr)
  obtain ⟨P,pow⟩ := ZF.exists_powerSet W X
  obtain ⟨τ,ot,po⟩ := gh_cj_local_wellordered Z CL e P
  have psmall := gh_larson_thin_power_countable Z real xsmall (imagePower pow) ot po small
  obtainₛ (point) F,ff,read := ⟪i ∈ I₀ ↦ A ∈ P | GhCjODMin(p,A,i)⟫ using I
  case value =>
    intro i ii
    obtain ⟨A,oa,ai⟩ := (codes i).mp ii
    exact ⟨A,(pow A).mpr oa.2.1,ai,fun B bi => ob_eval_unique_l I W ai.1 bi.1⟩
  have fi : L.IsSetInjectionFromTo I F I₀ P := by
    refine ⟨ff,?_⟩
    intro i j A ia ja
    have a := ((read i A).mp ia).2
    have b := ((read j A).mp ja).2
    have io := a.1.elim fun _ h => od_eval_ordinal_l I W h.1
    have jo := b.1.elim fun _ h => od_eval_ordinal_l I W h.1
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP W) io jo with eq|ij|ji
    · exact eq
    · exact (b.2 i ij a.1).elim
    · exact (a.2 j ji b.1).elim
  have bigI := KP.kp_injection_image_l (ZF.modelsKP W) K e.map e.inj e.full fi
  have iSmall : M.CardinalLessOrEqual J (e.map I₀) w := by
    obtain ⟨g,gi⟩ := psmall
    exact ZF.exists_compositionInjection Z J bigI gi
  obtain ⟨U,prod⟩ := ZF.exists_cartesianProduct W I I₀ I₀
  have bigProd : M.IsCartesianProduct J (e.map U) (e.map I₀) (e.map I₀) :=
    image_product_l (hEM:=W.1) (hPM:=KP.exists_pair (ZF.modelsKP W)) (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full prod
  have usmall := ZF.countable_product_l J Z real.1 iSmall iSmall bigProd
  obtain ⟨D,dP⟩ := ZF.exists_powerSet W U
  obtain ⟨ρ,or',wo⟩ := gh_cj_local_wellordered Z CL e D
  exact ⟨U,D,prod,dP,xsmall,iSmall,usmall,gh_larson_thin_power_countable Z real usmall (imagePower dP) or' wo small⟩

#print axioms gh_vopenka_countable_product_denses
end UltimateL.Intro.RankMarker
