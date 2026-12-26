import UltimateL_WoodinGHNormNativeHistory
import UltimateL_WoodinGHNormWholeHull
import UltimateL_WoodinGHNormSignedSeedNames

/-! For the actual normalized chart, the ordinal predecessor does not
admit even a partial, onto system of real names *inside its selected
successor*. Both the seed names and the full Jensen history are built
there. This says nothing about a real-indexed map existing outside. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "K₁" => ZF.models_kpi_l Z
attribute [local irreducible] ghNormExternalEval ghNormActualWindowRead
local_alias "ev" => ghNormExternalEval ghNormActualWindowRead
set_option maxHeartbeats 900000

theorem gh_norm_selected_index_unnameable {b : Basis M} {R x f g H B P S β U t : M.Domain}
    (bs : b.Valid Z R) (dc : Dc_d J b.w) (idx : Kc_index_d J b.w f g) (xr : M.mem x R)
    (sel : GhNormCanonicalFrame Z (b:=b) R (GhNormActualRaw Z ev b.w R b.T x f g) H B P S β U t) :
    ∃ α V, Ja_d S α V ∧ M.SuccessorOf β α ∧ (∃ i, M.mem i α) ∧ M.mem α U ∧
      ∀ L, M.mem L U → ¬ GhNormPartialNames (M:=M) R α L := by
  obtain ⟨α,V,stage,succ,nz,no⟩ := gh_norm_selected_predecessor_uncoded Z bs dc idx xr sel
  have seed := sel.genuine.seed
  have upper := sel.genuine.level
  have tv := ja_transitive_l S K₁ seed.transitive stage.2
  have step := ja_successor_l S K₁ stage.1 succ stage.2 upper.2
  have au := ja_ordinal_subset_l K₁ seed.transitive upper.1 upper.2 α succ.predecessor_mem
  obtain ⟨e,ez,_⟩ := bs.reals.1.1.1
  obtain ⟨S',jz⟩ := ja_value_exists_l S K₁ e
  have zeq := ja_zero_l S K₁ ez jz
  rw [zeq] at jz
  have su := ja_mem_l S K₁ (upper.1.empty_mem_of_nonempty K ⟨α,succ.predecessor_mem⟩ ez) jz upper.2
  have rs : M.mem R S := by
    obtain ⟨p,pair,tc⟩ := seed
    exact tc.1 p tc.2.1 R ((pair R).mpr (.inr rfl))
  obtain ⟨F,fu,fs⟩ := gh_norm_successor_signed_seed_names Z bs.reals idx bs.finite
    sel.genuine.generatorSubset sel.genuine.downset seed tv step su
  obtain ⟨G,gu,_,history⟩ := gh_norm_jensen_native_history_graph Z seed.transitive stage step
  refine ⟨α,V,stage,succ,nz,au,?_⟩
  intro L lu names
  obtain ⟨T,tu,ts⟩ := gh_norm_stage_from_named_index Z bs.reals idx seed.transitive stage step
    nz rs su au fu fs lu names gu history
  exact no T tu ts

theorem gh_norm_selected_index_no_surjection {b : Basis M} {R x f g H B P S β U t : M.Domain}
    (bs : b.Valid Z R) (dc : Dc_d J b.w) (idx : Kc_index_d J b.w f g) (xr : M.mem x R)
    (sel : GhNormCanonicalFrame Z (b:=b) R (GhNormActualRaw Z ev b.w R b.T x f g) H B P S β U t) :
    ∃ α V, Ja_d S α V ∧ M.SuccessorOf β α ∧ M.mem α U ∧
      ¬ ∃ L, M.mem L U ∧ M.IsSetFunctionFromTo J L R α ∧ M.IsSetSurjectiveOnto J L R α := by
  obtain ⟨α,V,stage,succ,_,au,no⟩ := gh_norm_selected_index_unnameable Z bs dc idx xr sel
  refine ⟨α,V,stage,succ,au,?_⟩
  rintro ⟨L,lu,fn,ont⟩
  exact no L lu (gh_norm_partial_names_of_surjection Z fn ont)

#print axioms gh_norm_selected_index_unnameable
#print axioms gh_norm_selected_index_no_surjection
end UltimateL.Intro.RankMarker
