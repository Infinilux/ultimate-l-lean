import UltimateL_WoodinGHLarsonExactProjection

/-! Actual low code with the literal original §9.3 payoff, before invoking ordinal determinacy. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

include Z in
theorem gh_larson_numbered_family_low_exact
    {w R θ D U κ z VSpace PSpace QSpace BSpace TSpace V PL QL BL TL Good E
      κwide Wwide Vwide Hwide δwide qwide : M.Domain}
    (real : Baire_d J w R) (dc : Dc_d J w)
    (ultra : FilterZF.Maximal_d (ℳ:=M) D U) (cc : FilterZF.Cc_d w D U)
    (ord : M.IsOrdinal κ) (bounds : GhVarAddressBound (M:=M) D VSpace V κ z)
    (ords : ∀ d A, Rd_entry_d d A V → M.IsOrdinal A)
    (pf : Fn0_d D PSpace PL) (qf : Fn0_d D QSpace QL)
    (bf : Fn0_d D BSpace BL) (tf : Fn0_d D TSpace TL)
    (good : M.mem Good U)
    (countable : ∀ d, M.mem d Good → ∀ A, Rd_entry_d d A V →
      ∃ e, Fn0_d w A e ∧ M.IsSetSurjectiveOnto J e w A)
    (loc : ∀ d, M.mem d Good → ∀ A P Q B τ,
      Rd_entry_d d A V → Rd_entry_d d P PL → Rd_entry_d d Q QL →
      Rd_entry_d d B BL → Rd_entry_d d τ TL → GhLarsonNumberedLocal Z w A P Q B τ E)
    (valid : ∀ d, M.mem d Good → ∀ A P Q B τ,
      Rd_entry_d d A V → Rd_entry_d d P PL → Rd_entry_d d Q QL →
      Rd_entry_d d B BL → Rd_entry_d d τ TL →
      GhLarsonGenericStructure Z w A P Q B τ ∧ GhLarsonDigitSeparation w P Q τ ∧
        ∃ p, M.mem p P)
    (points : ∀ x, Fn0_d w w x → M.mem x E → ∃ T A, M.mem A U ∧ M.MemberSubset A Good ∧
      ∀ d, M.mem d A → ∀ V' P Q B τ,
      Rd_entry_d d V' V → Rd_entry_d d P PL → Rd_entry_d d Q QL →
      Rd_entry_d d B BL → Rd_entry_d d τ TL → GhLarsonLocalCodePoint (M:=M) V' P Q B τ T x d)
    (big : Fn0_d D Wwide Vwide)
    (κsub : M.MemberSubset κ κwide)
    (narrow : ∀ d, M.mem d Good → ∀ A B, Rd_entry_d d A V → Rd_entry_d d B Vwide → M.MemberSubset A B)
    (wideF : ∀ f, M.mem f Hwide ↔ Fn0_d D κwide f ∧ GhVarAddressLarge (M:=M) U Vwide f)
    (wide : GhVarOrdinalAddress Z D U κwide Hwide δwide qwide)
    (inf : M.IsInfiniteCardinal J w θ) (low : M.mem δwide θ)
    : ∃ X Hs O Runs S Exact P Q B τ,
      GhLarsonStrongCodeOutput Z w X Hs O Runs S P Q B τ E ∧
      M.mem X θ ∧ GhLarsonGenericStructure Z w X P Q B τ ∧
      GhLarsonDigitSeparation w P Q τ ∧
      (∀ y, M.mem y Exact ↔ M.mem y Runs ∧ GhLarsonExactRun w P Q B τ E y) ∧
      ¬ ∃ σ, GhOrdinalWin (M:=M) false w X Hs O Runs Exact σ := by
  obtain ⟨_,_,X,_,_,Hs,O,Runs,S,Exact,P,Q,B,τ,read0,q0,_,code,shape,sep,spec,noII⟩ :=
    gh_larson_exact_strong_of_numbered_family Z real.1 dc ultra cc ord bounds ords pf qf bf tf
      good countable loc valid points
  have xt := gh_var_address_compare_literal Z ultra.1.base_l good big κsub narrow
    read0 wideF q0 wide inf.1.1 low
  exact ⟨X,Hs,O,Runs,S,Exact,P,Q,B,τ,code,xt,shape,sep,spec,noII⟩

#print axioms gh_larson_numbered_family_low_exact
end UltimateL.Intro.RankMarker
