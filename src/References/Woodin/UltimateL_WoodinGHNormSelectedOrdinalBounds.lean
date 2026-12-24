import UltimateL_WoodinGHNormConeOrder
import UltimateL_WoodinGHNormCountableOrder
import UltimateL_WoodinGHNormSelectedEarlyBound

/-! Genuine native lower bounds for the actual selected predecessor,
not hypotheses that it is externally large. In particular every ambient
countable predecessor and every predecessor at or below the full length
of the given generator's signed Wadge cone are excluded. -/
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
set_option maxHeartbeats 420000

 theorem gh_norm_selected_uncountable_predecessor {b : Basis M} {R x f g H B P S β U t : M.Domain}
    (bs : b.Valid Z R) (dc : Dc_d J b.w) (idx : Kc_index_d J b.w f g) (xr : M.mem x R)
    (sel : GhNormCanonicalFrame Z (b:=b) R (GhNormActualRaw Z ev b.w R b.T x f g) H B P S β U t) :
    ∃ α V, Ja_d S α V ∧ M.SuccessorOf β α ∧ ¬M.CardinalLessOrEqual J α b.w := by
  obtain ⟨α,V,stage,next,ne,_,no⟩ := gh_norm_selected_index_unnameable Z bs dc idx xr sel
  have seed := sel.genuine.seed
  have rs : M.mem R S := by
    obtain ⟨p,pr,tc⟩ := seed
    exact tc.1 p tc.2.1 R ((pr R).mpr (.inr rfl))
  refine ⟨α,V,stage,next,?_⟩
  intro count
  obtain ⟨L,lu,names⟩ := gh_norm_countable_index_internal Z bs.reals idx seed.transitive rs stage next
    sel.genuine.level.2 ne count
  exact no L lu names

 theorem gh_norm_selected_above_cone_length {b : Basis M} {R x f g H B P S β U t X γ W δ s : M.Domain}
    (bs : b.Valid Z R) (dc : Dc_d J b.w) (idx : Kc_index_d J b.w f g) (xr : M.mem x R)
    (sel : GhNormCanonicalFrame Z (b:=b) R (GhNormActualRaw Z ev b.w R b.T x f g) H B P S β U t)
    (ranked : RankedWadge (D:=M) b.w R X γ W) (rankB : Rd_entry_d B δ W) (nextB : M.SuccessorOf s δ) :
    ∃ α V, Ja_d S α V ∧ M.SuccessorOf β α ∧ M.mem s α := by
  obtain ⟨α,V,v,next,_,bound⟩ := gh_norm_selected_early_bound Z bs dc idx xr sel
  have seed := sel.genuine.seed
  have cone := sel.genuine.downset
  have br := sel.genuine.generatorSubset
  have bp := (cone B).mpr ⟨br,(gh_signed_iff_either_reduces Z bs.reals bs.finite br (B:=B)).mpr
    (.inl (reduces_refl Z bs.reals))⟩
  have seedmem : M.mem P S ∧ M.mem R S := by
    obtain ⟨p,pr,tc⟩ := seed
    exact ⟨tc.1 p tc.2.1 P ((pr P).mpr (.inl rfl)),tc.1 p tc.2.1 R ((pr R).mpr (.inr rfl))⟩
  obtain ⟨C,first⟩ := jh_step_exists_l K₁ S
  have sub := (jh_step_spec_l K₁ first).2.1
  have pc := sub P seedmem.1
  obtain ⟨G,gu,fn,onto⟩ := gh_norm_successor_wadge_listing Z bs.reals idx bs.finite seed.transitive first
    (sub R seedmem.2) (sub B (seed.transitive P seedmem.1 B bp)) br pc ⟨B,bp⟩ (fun Y yp=>(cone Y).mp yp)
  obtain ⟨T,h,tc,rank⟩ := gh_norm_cone_initial_ranking Z bs.reals idx bs.finite seed cone first ranked rankB nextB
  refine ⟨α,V,v,next,bound C P T h s G first pc tc rank ?_ (gh_norm_partial_names_of_surjection Z fn onto)⟩
  exact gh_norm_first_step_subset Z first v.1 next sel.genuine.level.2 G gu

 theorem gh_norm_hard_selected_above_generator {b : Basis M} {R x f g H B P S β U t E A S₀ U₀ β₀ ζ : M.Domain}
    (bs : b.Valid Z R) (dc : Dc_d J b.w) (idx : Kc_index_d J b.w f g) (xr : M.mem x R)
    (sel : GhNormCanonicalFrame Z (b:=b) R (GhNormActualRaw Z ev b.w R b.T x f g) H B P S β U t)
    (old : GhSlidingMinimum Z b.w R b.T x f g E A S₀ U₀ β₀ ζ) :
    ∃ α V X γ W δ s, Ja_d S α V ∧ M.SuccessorOf β α ∧
      RankedWadge (D:=M) b.w R X γ W ∧ Rd_entry_d B δ W ∧ M.SuccessorOf s δ ∧ M.mem s α := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,X,γ,W,rank,_,_⟩ := old
  obtain ⟨δ,_,bδ⟩ := rank.2.2.1.2.1 B ((rank.1 B).mpr sel.genuine.generatorSubset)
  obtain ⟨s,nextB⟩ := KP.exists_successor K δ
  obtain ⟨α,V,v,succ,bound⟩ := gh_norm_selected_above_cone_length Z bs dc idx xr sel rank bδ nextB
  exact ⟨α,V,X,γ,W,δ,s,v,succ,rank,bδ,nextB,bound⟩

#print axioms gh_norm_selected_uncountable_predecessor
#print axioms gh_norm_selected_above_cone_length
#print axioms gh_norm_hard_selected_above_generator
end UltimateL.Intro.RankMarker
