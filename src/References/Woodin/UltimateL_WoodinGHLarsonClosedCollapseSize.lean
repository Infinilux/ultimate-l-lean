import UltimateL_WoodinGHLarsonCollapseCHBound
import YesMetaZFC.SetTheory.Card.PowerFunction

/-! Countable subsets of a continuum-sized carrier have continuum
many internal codes. The countable closed collapse of P(ω) can
therefore use its genuine conditions, not a separately assumed
small surrogate. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

private set_predicate GhLarsonRangeInside / ghLarsonRangeInside_m (w D S f) in M :=
  ⟪∀ x, x ∈ S ↔ x ∈ D ∧ ∃ i ∈ w, rd_entry0_sat_l(i,x,f)⟫

include C in
/-- Receive the actual countable sets; choose internal enumerations
with a single blank value outside D. This also handles S = ∅. -/
theorem gh_larson_countable_parts_le_power_omega
    {w A δ D B f₀ : M.Domain} (hw : M.IsOmega w) (pow : M.IsPowerSetOf A w)
    (inf : M.IsInfiniteCardinal J w δ) (toA : M.IsSetBijectionFromTo J f₀ δ A)
    (param : M.CardinalLessOrEqual J D δ)
    (parts : ∀ S, M.mem S B → M.MemberSubset S D ∧ M.CardinalLessOrEqual J S w) :
    M.CardinalLessOrEqual J B A := by
  classical
  obtainₛ T,t := ⟪{D}⟫
  obtainₛ E,e := ⟪D ∪ T⟫
  have ext x : M.mem x E ↔ M.mem x D ∨ x = D := by
    simpa only [t x] using e x
  obtain ⟨V,sp⟩ := ZF.exists_functionSpace Z J w E
  have can S (sb : M.mem S B) : ∃ f, M.mem f V ∧ GhLarsonRangeInside w D S f := by
    obtain ⟨sd,i,ii⟩ := parts S sb
    obtainₛ (point) f,ff,read := ⟪n ∈ w ↦ x ∈ E |
      rd_entry0_sat_l(x,n,i) ∨ (x = D ∧ ¬ ∃ y, rd_entry0_sat_l(y,n,i))⟫ using J
    case value =>
      intro n nw
      by_cases hit : ∃ x, Rd_entry_d x n i
      · obtain ⟨x,xn⟩ := hit
        refine ⟨x,(ext x).mpr (.inl (sd x (ii.1.input_mem_of_pairMember xn))),.inl xn,?_⟩
        rintro y (yn|⟨_,no⟩)
        · exact ii.2 x y n xn yn
        · exact (no ⟨x,xn⟩).elim
      · refine ⟨D,(ext D).mpr (.inr rfl),.inr ⟨rfl,hit⟩,?_⟩
        rintro y (yn|⟨yd,_⟩)
        · exact (hit ⟨y,yn⟩).elim
        · exact yd.symm
    refine ⟨f,(sp f).mpr ff,fun x => ⟨?_,?_⟩⟩
    · intro xs
      obtain ⟨n,nw,xn⟩ := ii.1.2.2 x xs
      exact ⟨sd x xs,n,nw,(read n x).mpr ⟨nw,.inl xn⟩⟩
    · rintro ⟨xd,n,_,nx⟩
      rcases ((read n x).mp nx).2 with xn|⟨xd',_⟩
      · exact ii.1.input_mem_of_pairMember xn
      · exact (KP.mem_irrefl_d K D (xd' ▸ xd)).elim
  let ρ : Env M 2 := ⟨fun i => [w,D].get i,fun _ => w⟩
  let φ : BinarySchema 2 := ⟨closedₛ ghLarsonRangeInside_m (.bound 2) (.bound 3) (.bound 1) .newest⟩
  have same S f : φ.denote ρ S f ↔ GhLarsonRangeInside w D S f := by
    simp only [φ,schema_eval,ghLarsonRangeInside_sat_l Z.1]
    rfl
  obtain ⟨H,hf,hr⟩ := ZFC.uniformize_formula_l J C φ ρ (X:=B) (Y:=V)
    fun S sb => (can S sb).imp fun f h => ⟨h.1,(same S f).mpr h.2⟩
  have hi : M.IsSetInjectionFromTo J H B V := ⟨hf,fun S S' f sf s'f =>
    Z.1.eq_of_same_members S S' fun x =>
      ((same S f).mp (hr S f sf) x).trans (((same S' f).mp (hr S' f s'f) x).symm)⟩
  obtain ⟨G,g⟩ := ZF.infinite_insert_l J Z hw inf param ext
  obtain ⟨g',g'a⟩ := ZF.exists_compositionInjection Z J g toA.1
  obtain ⟨V',sp'⟩ := ZF.exists_functionSpace Z J w A
  obtain ⟨u,ub⟩ := ZF.exists_identityBijection Z J w
  obtain ⟨F,fi⟩ := ZF.exists_functionSpaceTransportInjection Z J sp sp' ub g'a
  have ww : M.CardinalLessOrEqual J w w := ⟨u,ub.1⟩
  obtain ⟨q,qa⟩ := ZF.power_function_bound_l J Z hw ⟨ZF.omega_cardinal_l J Z hw,ww⟩ ww pow sp'
  obtain ⟨p,pi⟩ := ZF.exists_compositionInjection Z J hi fi
  exact ZF.exists_compositionInjection Z J pi qa

include C in
/-- Exact cardinal bound for the condition set of the closed CH
collapse: each condition is one countable subset of Ω × P(ω). -/
theorem gh_larson_closed_ch_conditions_small {w A Ω D B : M.Domain}
    (hw : M.IsOmega w) (pow : M.IsPowerSetOf A w)
    (first : M.IsHartogsNumber J Ω w) (prod : M.IsCartesianProduct J D Ω A)
    (parts : ∀ p, M.mem p B → M.MemberSubset p D ∧ M.CardinalLessOrEqual J p w) :
    M.CardinalLessOrEqual J B A := by
  have cantor := ZF.cardinalLess_powerSet Z J pow
  have ΩA : M.CardinalLessOrEqual J Ω A := by
    apply Classical.byContradiction
    intro no
    exact cantor.2 (ZF.equinumerous_of_cardinalLessOrEqual Z J cantor.1
      (gh_larson_ground_bound_of_no_hartogs C first no))
  obtain ⟨δ,card,bj⟩ := ZFC.cardinal_rep_l J C A
  obtain ⟨f,toA⟩ := bj
  obtain ⟨g,fromA⟩ := ZF.exists_inverseBijection Z J toA
  obtain ⟨t,tw⟩ := cantor.1
  have wδ := ZF.exists_compositionInjection Z J tw fromA.1
  have inf : M.IsInfiniteCardinal J w δ := ⟨card,wδ⟩
  obtain ⟨b,bb⟩ := ΩA
  have Ωδ := ZF.exists_compositionInjection Z J bb fromA.1
  have Dδ := ZF.infinite_product_l J Z hw inf Ωδ ⟨g,fromA.1⟩ prod
  exact gh_larson_countable_parts_le_power_omega C hw pow inf toA Dδ parts

#print axioms gh_larson_countable_parts_le_power_omega
#print axioms gh_larson_closed_ch_conditions_small
end UltimateL.Intro.RankMarker
