import UltimateL_WoodinGHLarsonNumberedStrong
import UltimateL_WoodinGHLarsonFilterWiden
import UltimateL_WoodinGHLarsonAddressCompare
import UltimateL_WoodinGHLarsonStrongProjection

/-! Feed the actual derived strong code into the original projection
theorem, preserving the same E and same ambient model. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

include Z in
theorem gh_larson_strong_output_projection
    {w X Hs O Runs S P Q B τ E R θ κ : M.Domain}
    (code : GhLarsonStrongCodeOutput Z w X Hs O Runs S P Q B τ E)
    (real : Baire_d J w R) (inf : M.IsInfiniteCardinal J w κ)
    (det : GhOrdinalDeterminacy Z w R θ)
    (lt : M.mem X θ) (sub : M.MemberSubset X κ)
    (ne : ∃ x, Fn0_d w w x ∧ M.mem x E) :
    GhOrdinaryProjection Z w κ E := by
  have nz : ∃ a, M.mem a X := by
    obtain ⟨x,xf,xe⟩ := ne
    obtain ⟨F,g,_⟩ := (code.exact x xf).mp xe
    obtain ⟨p,pf⟩ := g.2.2.1
    exact ⟨p,g.2.1 p pf⟩
  refine gh_larson_9_4_of_strong_ordinal_code Z (L:=Q) real inf det lt nz sub
    code.legal code.histories code.plays code.parity code.denseRows code.digitBound ?_ ?_ ?_ code.noSecond
  · intro x xf xe
    obtain ⟨F,g,v⟩ := (code.exact x xf).mp xe
    have wider := gh_larson_filter_widen sub (fun a => (code.legal a).mpr) (P:=P) (Q:=Q) (B:=B) (G:=F)
    exact ⟨F,wider.mp g,v⟩
  · intro y ys
    exact ((code.payoff y).mp ys).1
  · intro y ys
    exact ((code.payoff y).mp ys).2

include Z in
theorem gh_larson_numbered_family_projection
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
    (det : GhOrdinalDeterminacy Z w R θ) (ne : ∃ x, Fn0_d w w x ∧ M.mem x E) :
    GhOrdinaryProjection Z w θ E := by
  obtain ⟨_,_,X,_,_,_,_,_,_,_,_,_,_,read0,q0,_,code⟩ :=
    gh_larson_strong_of_numbered_local_family Z real.1 dc ultra cc ord bounds ords pf qf bf tf
      good countable loc points
  have xt := gh_var_address_compare_literal Z ultra.1.base_l good big κsub narrow
    read0 wideF q0 wide inf.1.1 low
  exact gh_larson_strong_output_projection Z code real inf det xt
    (inf.1.1.transitive.memberSubset xt) ne

#print axioms gh_larson_strong_output_projection
#print axioms gh_larson_numbered_family_projection
end UltimateL.Intro.RankMarker
