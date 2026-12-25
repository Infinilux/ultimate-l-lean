import UltimateL_WoodinGHSteelLimitAbsolutePair
import YesMetaZFC.Model.SetTheory.ProjectReflection

/-! DMT §6.4 Case 1: simultaneous complementation from individual probes
in an arbitrary ZFC ground. Countability is only a proof device for the
forcing truth theorem; neither the family nor the resulting pair lives
in the auxiliary countable model. -/
namespace UltimateL.Intro.WeakCollapse.ReflectingMeasures
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open UltimateL.Sealing UltimateL.Sealing.Measure
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

private set_predicate SteelAllSmallInput / steelAllSmallInput_m (a:4) bound in M
    using Z, Z.1, I, K satisfies steelAllSmallInput_sat_l :=
  ⟪Formula.satisfies_isOmega_iff(a[1]) ∧ KP.ord0_sat_l(a[0]) ∧ a[1] ∈ a[0] ∧
    ∀ P U ν, ν ∈ a[0] → P ⊆ ν → (∃ p, p ∈ P) → cond_order_sat_l(P,U,P) →
      ∃ Γ Q F T S, groundPair_sat_l(a[1] ,a[2] ,a[3] ,Γ,Q,F,T,S) ∧
      cr_force_cover_sat_l(P,U,a[1] ,Q,F,T,S)⟫

private set_predicate SteelAllSmallOutput / steelAllSmallOutput_m (a:4) bound in M
    using Z, Z.1, I, K satisfies steelAllSmallOutput_sat_l :=
  ⟪∃ H Y F T S, KP.ord0_sat_l(H) ∧ groundPair_sat_l(a[1] ,a[2] ,a[3] ,H,Y,F,T,S) ∧
    ∀ P U, Formula.satisfies_cardinalLess_iff(P,a[0]) → cond_order_sat_l(P,U,P) →
      qComplements_sat_l(P,U,a[1] ,Y,F,T,S)⟫

include C in
/-- One actual pair in the same ground, chosen before quantifying over
any poset of size strictly below the cutoff. The target posets need not
already be coded as subsets of an ordinal. -/
theorem steel_all_small_pairs {w R L A : M.Domain}
    (hw : M.IsOmega w) (oL : M.IsOrdinal L) (wL : M.mem w L)
    (probes : SteelSmallOrdinalProbes C w R L A) :
    ∃ H Y F T S, M.IsOrdinal H ∧ GroundPair Z w R A H Y F T S ∧
      ∀ P U, M.CardinalLess I P L → Cond_order_d M P U P →
        QComplements (M:=M) P U w Y F T S := by
  let ρ : Env M 4 := ⟨fun i => [L,w,R,A].get i,fun _ => w⟩
  obtain ⟨N,_,th,η,move,f,onto⟩ := FirstOrderSemantics.countable_env_l M Z.1 ρ
  let CN := (th ZFC).mpr C
  have pm := (steelAllSmallInput_sat_l C ρ).mpr
    ⟨hw,oL,wL,fun _ _ _ νL sub ne O => probes νL sub ne O⟩
  obtain ⟨hn,on,wn,pn⟩ := (steelAllSmallInput_sat_l CN η).mp
    ((move _ steelAllSmallInput_m_freeClosed).mp pm)
  have localProbes : SteelSmallOrdinalProbes CN (η.bound 1) (η.bound 2) (η.bound 0) (η.bound 3) :=
    fun {_ _ _} νL sub ne O => pn _ _ _ νL sub ne O
  have out := steel_limit_absolute_complements CN hn on wn ⟨f,onto⟩ localProbes
  exact (steelAllSmallOutput_sat_l C ρ).mp ((move _ steelAllSmallOutput_m_freeClosed).mpr
    ((steelAllSmallOutput_sat_l CN η).mpr out))

#print axioms steel_all_small_pairs
end UltimateL.Intro.WeakCollapse.ReflectingMeasures
