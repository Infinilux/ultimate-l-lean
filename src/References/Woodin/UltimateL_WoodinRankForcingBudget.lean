import UltimateL_Intro_RankReflection
import YesMetaZFC.Model.Forcing.Ground.Collapse
import YesMetaZFC.SetTheory.Card.ChoiceCardinality
import YesMetaZFC.SetTheory.CumulativeFunction

/-! The small-forcing name budgets needed in Goldberg--Hathaway
Lemma 9.3 can be read in the actual ZFC rank cut. In particular the
whole power set of the name carrier already has an ordinal size bound
below the cut height, computed inside the cut. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal LargeCardinal
open UltimateL.Sealing
universe u
variable {M : Structure.{u}} (Z : M.Models ZF) (d : RankCut Z)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => d.model Z
local_alias "tr" => v_transitive_l I d.rank

private theorem cutFull (p : K.Domain) (x : M.Domain) :
    M.mem x p.val ↔ ∃ q : K.Domain, K.mem q p ∧ q.val = x :=
  ⟨fun h => ⟨⟨x,tr p.val p.property x h⟩,h,rfl⟩,
    fun ⟨_,h,eq⟩ => eq ▸ h⟩

private theorem cutInj : Function.Injective (fun x : K.Domain => x.val) :=
  fun _ _ h => Subtype.ext h

variable (C : K.Models ZFC)
local_alias "W" => ZFC.models_zf_l C
local_alias "J" => kp_pair_l (ZF.modelsKP W)
include C
set_option maxHeartbeats 45000

/-- All ambient subsets of a set in the rank cut are already in the cut.
The cut's actual power set is therefore an ambient power set, and the
cut's cardinal injection maps to a literal ambient cardinal bound
whose ordinal is below the cut height. -/
theorem rank_power_cardinal_bound (D : K.Domain) :
    ∃ P μ : K.Domain, M.IsPowerSetOf P.val D.val ∧ M.IsOrdinal μ.val ∧
      M.mem μ.val d.α ∧ M.CardinalLessOrEqual I P.val μ.val := by
  obtain ⟨P,hP⟩ := ZF.exists_powerSet W D
  have outer : M.IsPowerSetOf P.val D.val := fun x => by
    constructor
    · intro hx y hy
      let b : K.Domain := ⟨x,tr P.val P.property x hx⟩
      let c : K.Domain := ⟨y,tr b.val b.property y hy⟩
      exact ((hP b).mp hx) c hy
    · intro h
      let b : K.Domain := ⟨x,v_subset_mem_l I d.rank D.property h⟩
      exact (hP b).mpr (fun a ha => h a.val ha)
  obtain ⟨μ,g,cμ,gF,gO⟩ := ZFC.ordinal_enum_l C J P
  obtain ⟨f,bf⟩ := ZFC.surjection_bound_l J C gF gO
  have oμ : M.IsOrdinal μ.val :=
    (KP.kp_ord_image_l (ZF.modelsKP W) (ZF.modelsKP Z) (fun x : K.Domain => x.val) (cutInj Z d) (cutFull Z d)).mp cμ
  have bf' : M.IsSetInjectionFromTo I f.val P.val μ.val :=
    image_injection_l (hEN := Z.1) (hPN := KP.exists_pair (ZF.modelsKP Z)) (fun x : K.Domain => x.val) (cutInj Z d) (cutFull Z d) bf
  exact ⟨P,μ,outer,oμ,ZF.v_ordinal_height_l Z d.rank oμ μ.property,f.val,bf'⟩

/-- Both budgets in the measured-complement construction are bounded by
the cut itself: the whole ambient powerset of omega and that of the
actual canonical name carrier omega times the chosen poset. This
takes no inaccessibility assumption on the ambient Θ. -/
theorem rank_measured_complement_budgets (ω B : K.Domain) :
    ∃ S P₀ P₁ μ₀ μ₁ : K.Domain, M.IsCartesianProduct I S.val ω.val B.val ∧
      M.IsPowerSetOf P₀.val ω.val ∧ M.IsPowerSetOf P₁.val S.val ∧
      M.IsOrdinal μ₀.val ∧ M.IsOrdinal μ₁.val ∧
      M.mem μ₀.val d.α ∧ M.mem μ₁.val d.α ∧
      M.CardinalLessOrEqual I P₀.val μ₀.val ∧
      M.CardinalLessOrEqual I P₁.val μ₁.val := by
  obtain ⟨S,prod⟩ := ZF.exists_cartesianProduct W J ω B
  obtain ⟨P₀,μ₀,p₀,o₀,m₀,b₀⟩ := rank_power_cardinal_bound Z d C ω
  obtain ⟨P₁,μ₁,p₁,o₁,m₁,b₁⟩ := rank_power_cardinal_bound Z d C S
  have pr := image_product_l (hEN := Z.1) (hPN := KP.exists_pair (ZF.modelsKP Z))
    (fun x : K.Domain => x.val) (cutInj Z d) (cutFull Z d) prod
  exact ⟨S,P₀,P₁,μ₀,μ₁,pr,p₀,p₁,o₀,o₁,m₀,m₁,b₀,b₁⟩

#print axioms rank_power_cardinal_bound
#print axioms rank_measured_complement_budgets
end UltimateL.Intro.RankMarker
