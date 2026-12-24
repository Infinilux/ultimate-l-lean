import UltimateL_WoodinGHLarsonExactPayoff
import UltimateL_WoodinGHLarsonStrategyOperations
import UltimateL_WoodinGHDiagonalSlice
import UltimateL_WoodinGHEvenEnumeration

/-! No winning II strategy once the actual induced local charts
read only E. The closure schedule and the slice are both constructed. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

include Z in
theorem gh_larson_diagonal_exact_no_second
    {w X Hs O Runs P Q B τ E W D U κ z H YSpace V G L Good : M.Domain}
    (hw : M.IsOmega w) (turns : M.MemberSubset O w)
    (hist : Fseq_space_d J w X Hs) (runs : M.IsFunctionSpace J Runs w X)
    (Wspec : ∀ y, M.mem y W ↔ M.mem y Runs ∧ GhLarsonExactRun w P Q B τ E y)
    (bu : M.mem Good U)
    (countable : ∀ d, M.mem d Good → ∀ Y, Rd_entry_d d Y V →
      ∃ e, Fn0_d w Y e ∧ M.IsSetSurjectiveOnto J e w Y)
    (parity : Gs_parity_d (M:=M) w O)
    (diagonal : ∀ Ar Ops, Fn0_d w w Ar → M.IsSetFunction J Ops →
      (∀ i O', Rd_entry_d i O' Ops → M.IsSetFunction J O') →
      (∀ i j, M.mem i w → M.mem j w → Rd_entry_d i j Ar →
        ∀ t, Fn0_d j X t → ∃ O' a, Rd_entry_d i O' Ops ∧ Rd_entry_d t a O' ∧ M.mem a X) →
      ∃ q, GhSameSDiagonalInput Z w D U κ z H X YSpace V G L q Ar Ops)
    (validIso : ∀ d Y Range f, M.mem d Good → Rd_entry_d d Y V →
      M.IsSetFunctionFromTo J f Y Range → M.IsSetSurjectiveOnto J f Y Range →
      M.IsSetInjective J f → M.MemberSubset Range X →
      (∀ k, M.mem k w → ∀ x y a b, Rd_entry_d x a f → Rd_entry_d y b f →
        (GhSliceGlobalRel (M:=M) G k a b ↔ GhSliceLocalRel (M:=M) L d k x y)) →
      GhLarsonRestrictedValid w P Q B τ Range)
    (soundIso : ∀ d Y Range f, M.mem d Good → Rd_entry_d d Y V →
      M.IsSetFunctionFromTo J f Y Range → M.IsSetSurjectiveOnto J f Y Range → M.MemberSubset Range X →
      (∀ k, M.mem k w → ∀ x y a b, Rd_entry_d x a f → Rd_entry_d y b f →
        (GhSliceGlobalRel (M:=M) G k a b ↔ GhSliceLocalRel (M:=M) L d k x y)) →
      ∀ F x, Fn0_d w w x → GhLarsonFilterOn P Q B Range F →
        GhLarsonValueOn w τ F x → M.mem x E) :
    ¬ ∃ σ, GhOrdinalWin (M:=M) false w X Hs O Runs W σ := by
  refine gh_larson_no_second_of_valid_closed_ranges Z hw turns runs Wspec ?_
  intro σ sf
  obtain ⟨Ar,Ops,arf,ar,opsf,one,total,row⟩ := gh_larson_strategy_operations Z hist sf
  obtain ⟨q,input⟩ := diagonal Ar Ops arf opsf one total
  obtain ⟨d,Y,Range,f,dg,dY,iso⟩ := gh_sameS_countable_slice Z input bu countable
  obtain ⟨e,ef,eo⟩ := iso.enumeration
  obtain ⟨en,enf,enn⟩ := gh_even_clock_enumeration Z hw parity turns (fn0_function_l K ef) eo
  obtain ⟨Hf,hs⟩ := ZF.fseq_space_exists_l J Z hw Range
  have hsub : M.MemberSubset Hf Hs := by
    intro h hh
    obtain ⟨n,nw,hf⟩ := (hs h).mp hh
    refine (hist h).mpr ⟨n,nw,hf.1,hf.2.1,?_⟩
    intro i inn
    obtain ⟨a,arange,ia⟩ := hf.2.2 i inn
    exact ⟨a,iso.subset a arange,ia⟩
  refine ⟨Range,Hf,en,iso.subset,hs,hsub,enf,enn,?_,?_,?_⟩
  · intro h hh p hp
    obtain ⟨n,nw,hf⟩ := (hs h).mp hh
    have hf' : Fn0_d n X h := by
      apply fn0_of_function_l K
      refine ⟨hf.1,hf.2.1,?_⟩
      intro i inn
      obtain ⟨a,arange,ia⟩ := hf.2.2 i inn
      exact ⟨a,iso.subset a arange,ia⟩
    have nn := (ar n n).mpr ⟨nw,rfl⟩
    obtain ⟨O',a,no,ha,_⟩ := total n n nw nw nn h hf'
    exact iso.closed n nw n nw nn h (fn0_of_function_l K hf) O' p no
      ((row n O' no h p).mpr ⟨hf',hp⟩)
  · exact validIso d Y Range f dg dY iso.function iso.onto iso.injective iso.subset iso.atomic
  · exact soundIso d Y Range f dg dY iso.function iso.onto iso.subset iso.atomic

#print axioms gh_larson_diagonal_exact_no_second
end UltimateL.Intro.RankMarker
