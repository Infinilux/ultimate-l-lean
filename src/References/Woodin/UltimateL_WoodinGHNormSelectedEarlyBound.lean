import UltimateL_WoodinGHNormSelectedIndex
import UltimateL_WoodinGHNormPrewellorderNames

/-! The predecessor in the selected frame is strictly larger than the
length of every genuine early prewellorder whose domain has internal
real names. The rank function itself is allowed to be entirely external
to the Jensen levels; only the domain and comparison must be early. -/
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
set_option maxHeartbeats 550000

theorem gh_norm_selected_early_bound {b : Basis M} {R x f g H B P S β U t : M.Domain}
    (bs : b.Valid Z R) (dc : Dc_d J b.w) (idx : Kc_index_d J b.w f g) (xr : M.mem x R)
    (sel : GhNormCanonicalFrame Z (b:=b) R (GhNormActualRaw Z ev b.w R b.T x f g) H B P S β U t) :
    ∃ α V, Ja_d S α V ∧ M.SuccessorOf β α ∧ M.mem α U ∧
      ∀ C D T h ell F, Jh_step_d S C → M.mem D C → M.mem T C → GhNormActualRanking Z D T h ell →
        M.mem F U → GhNormPartialNames (M:=M) R D F → M.mem ell α := by
  obtain ⟨α,V,stage,next,_,au,no⟩ := gh_norm_selected_index_unnameable Z bs dc idx xr sel
  have seed := sel.genuine.seed
  have rs : M.mem R S := by
    obtain ⟨p,pair,tc⟩ := seed
    exact tc.1 p tc.2.1 R ((pair R).mpr (.inr rfl))
  have ru := ja_seed_l S K₁ sel.genuine.level.2 R rs
  refine ⟨α,V,stage,next,au,?_⟩
  intro C D T h ell F first dc' tc rank fu names
  have nole (le : M.MemberSubset α ell) : False := by
    obtain ⟨L,lu,ln⟩ := gh_norm_prewellorder_names Z rank seed.transitive first dc' tc stage le next
      sel.genuine.level.2 ru fu names
    exact no L lu ln
  rcases KP.ordinal_trichotomy_l K stage.1 rank.ordinal with eq | al | la
  · exact False.elim (nole (fun i ia => eq ▸ ia))
  · exact False.elim (nole (rank.ordinal.transitive α al))
  · exact la

#print axioms gh_norm_selected_early_bound
end UltimateL.Intro.RankMarker
