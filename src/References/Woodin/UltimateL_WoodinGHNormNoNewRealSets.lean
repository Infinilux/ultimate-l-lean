import UltimateL_WoodinGHNormAcceptability
/-! A genuine acceptability consequence, not merely a prepared descent:
if this seeded successor contains its set of *all* its real subsets,
it adds no real sets at all over the preceding Jensen level. In
particular the chosen canonical family's original real set itself is
already in the true predecessor. This is not an OD reading there. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "K₁" => ZF.models_kpi_l Z
set_option maxHeartbeats 1500000

attribute [local irreducible] ghNormExternalEval ghNormActualWindowRead
local_alias "ev" => ghNormExternalEval ghNormActualWindowRead
variable {b : Basis M} {R x f g H B P S β U t : M.Domain}

theorem gh_norm_selected_no_new_real_sets (bs : b.Valid Z R) (dc : Dc_d J b.w) (idx : Kc_index_d J b.w f g)
    (xr : M.mem x R) (sel : GhNormCanonicalFrame Z (b:=b) R (GhNormActualRaw Z ev b.w R b.T x f g) H B P S β U t) :
    ∃ α V, Ja_d S α V ∧ M.SuccessorOf β α ∧ ∀ Y,M.MemberSubset Y R → (M.mem Y U ↔ M.mem Y V) := by
  obtain ⟨α,V,stage,succ,nz,αu,_⟩ := gh_norm_selected_index_unnameable Z bs dc idx xr sel
  have seed := sel.genuine.seed
  have upper := sel.genuine.level
  have tv := ja_transitive_l S K₁ seed.transitive stage.2
  have step := ja_successor_l S K₁ stage.1 succ stage.2 upper.2
  obtain ⟨e,ez,_⟩ := bs.reals.1.1.1
  obtain ⟨S',jz⟩ := ja_value_exists_l S K₁ e
  have zeq := ja_zero_l S K₁ ez jz
  rw [zeq] at jz
  have su : M.mem S U := ja_mem_l S K₁ (upper.1.empty_mem_of_nonempty K ⟨α,succ.predecessor_mem⟩ ez) jz upper.2
  have rs : M.mem R S := by
    obtain ⟨p,pair,tc⟩ := seed
    exact tc.1 p tc.2.1 R ((pair R).mpr (.inr rfl))
  obtain ⟨F,fu,fs⟩ := gh_norm_successor_signed_seed_names Z bs.reals idx bs.finite sel.genuine.generatorSubset
    sel.genuine.downset seed tv step su
  obtain ⟨Q,qu,qq⟩ := gh_norm_selected_native_powerset Z bs dc idx xr sel
  exact ⟨α,V,stage,succ,gh_norm_successor_no_new_real_sets Z bs.reals idx seed.transitive stage step nz rs su αu fu fs qu qq⟩

theorem gh_norm_packed_family_in_predecessor {D : M.Domain}
    (bs : b.Valid Z R) (dc : Dc_d J b.w) (idx : Kc_index_d J b.w f g) (ad : AD_d J) (xr : M.mem x R)
    (pack : GhPackedRead R x f g D ghNormFinalValid ghNormFinalEval)
    (sel : GhNormCanonicalFrame Z (b:=b) R (GhNormActualRaw Z ev b.w R b.T x f g) H B P S β U t)
    (dr : M.MemberSubset D R) : ∃ α V, M.SuccessorOf β α ∧ Ja_d S α V ∧ M.mem D V := by
  obtain ⟨α,V,stage,next,same⟩ := gh_norm_selected_no_new_real_sets Z bs dc idx xr sel
  exact ⟨α,V,next,stage,(same D dr).mp ((gh_packed_family_selected_stage Z bs dc idx ad xr pack sel
    ⟨α,next.predecessor_mem⟩).1)⟩

#print axioms gh_norm_selected_no_new_real_sets
#print axioms gh_norm_packed_family_in_predecessor
end UltimateL.Intro.RankMarker
