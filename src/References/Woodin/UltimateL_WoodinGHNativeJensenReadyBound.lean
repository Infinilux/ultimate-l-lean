import UltimateL_WoodinGHLeastOriginalRootLayer

/-! A ready relative Jensen layer has the actual nonzero limit index
which is its true ordinal height. To place it below an ordinal cutoff
one must actually omit an ordinal below that cutoff. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z

include Z
theorem gh_relative_jensen_indices_injective {S α β U : M.Domain}
    (a : Ja_d S α U) (b : Ja_d S β U) : α = β := by
  rcases KP.ordinal_trichotomy_l K a.1 b.1 with eq|ab|ba
  · exact eq
  · exact (KP.mem_irrefl_d K U (ja_mem_l S (ZF.models_kpi_l Z) ab a.2 b.2)).elim
  · exact (KP.mem_irrefl_d K U (ja_mem_l S (ZF.models_kpi_l Z) ba b.2 a.2)).elim

theorem gh_native_jensen_ready_height {β T S : M.Domain}
    (lev : Ja_d S β T) (tr : M.TransitiveSet T)
    (st : M.mem S T) (ready : GhReadyAt (M := M) S T st) :
    M.IsLimitOrdinal β ∧
      (∀ a, M.mem a β ↔ M.mem a T ∧ M.IsOrdinal a) := by
  obtain ⟨b,lim,lv,ht,_⟩ := gh_ready_limit Z tr st ready
  have eq := gh_relative_jensen_indices_injective Z lv lev
  exact eq ▸ ⟨lim,ht⟩

/-- A bound on readiness below a proposed (kappa) is an extra real
mathematical fact, equivalent to omitting a specific ordinal below it. -/
theorem gh_native_jensen_ready_below_iff {β T S κ : M.Domain}
    (lev : Ja_d S β T) (tr : M.TransitiveSet T)
    (st : M.mem S T) (ready : GhReadyAt (M := M) S T st)
    (ok : M.IsOrdinal κ) :
    M.mem β κ ↔ ∃ a, M.mem a κ ∧ ¬ M.mem a T := by
  have h := (gh_native_jensen_ready_height Z lev tr st ready).2
  constructor
  · intro bk
    exact ⟨β,bk,fun bt => KP.mem_irrefl_d K β ((h β).mpr ⟨bt,lev.1⟩)⟩
  · rintro ⟨a,ak,no⟩
    rcases KP.ordinal_trichotomy_l K lev.1 (ok.mem ak) with eq|ba|ab
    · exact eq.symm ▸ ak
    · exact ok.transitive a ak β ba
    · exact (no ((h a).mp ab).1).elim

#print axioms gh_relative_jensen_indices_injective
#print axioms gh_native_jensen_ready_height
#print axioms gh_native_jensen_ready_below_iff
end UltimateL.Intro.RankMarker
