import UltimateL_WoodinGHNormAnchoredPassingMinimum
import UltimateL_WoodinGHNormRudWadge
import UltimateL_WoodinGHSlidingHard

/-! The original hard cut really embeds in the *real part* of the
anchored minimal predecessor. Every genuinely new real set at its
successor is thus outside the original cut, dominates both signs of
the original least witness, and cannot be ordinary-positive in the
putative hard case. This is the exact remaining contradiction target,
not an assertion that a positive tree exists. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "P₀" => ZF.models_kpi_l Z
set_option maxHeartbeats 1600000

theorem gh_norm_anchored_hard_cut {w R f g I x E₀ A₀ S₀ U₀ β₀ ζ E S γ V : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (words : Fseq_space_d J w w I)
    (hard : GhSlidingHard Z w R I x f g E₀ A₀ S₀ U₀ β₀ ζ)
    (ss : M.TransitiveSet S) (rs : M.mem R S) (stage : Ja_d S γ V) (nz : ∃i,M.mem i γ)
    (ev : M.mem E V) (er : M.MemberSubset E R) (yes : GhFixedGoal (M:=M) x f g E R) :
    M.mem E₀ V ∧ (∀ Y,M.mem Y U₀ → M.MemberSubset Y R → M.mem Y V) ∧
    (∀ D,M.MemberSubset D R → ¬M.mem D V →
      ¬M.mem D U₀ ∧ Reduces (M:=M) w R E₀ D ∧ FlipReduces (M:=M) w R E₀ D ∧
      ¬GhSignedReducible Z R I D E ∧ ∀κ,M.IsOrdinal κ → ¬GhOrdinaryProjection Z w κ D) := by
  have tv := ja_transitive_l S P₀ ss stage.2
  have rud := gh_flat_closed_stage Z stage nz
  have rv := ja_seed_l S P₀ stage.2 R rs
  have allOrdinary := hard.2.2.1
  obtain ⟨er₀,_,least,_,_,_,_,_,_,_,_,sharp,_,_,P',a,G,rank,ez,cut⟩ := hard.1
  have e₀v := gh_norm_rud_signed_downward Z real idx words tv rud rv ev er₀ er (least E er yes)
  have allOld Y (yu : M.mem Y U₀) (yr : M.MemberSubset Y R) : M.mem Y V := by
    have yp := (rank.1 Y).mpr yr
    obtain ⟨ρ,ra,ye⟩ := rank.2.2.1.2.1 Y yp
    have h := rank.2.2.1.bound_l ez
    have re := ((rank.2.2.2.2 Y yp E₀ h.1 ρ ra ζ h.2 ye ez).mpr ((cut Y ρ ye).mp yu)).1
    exact gh_norm_rud_continuous_preimage Z real idx tv rud rv e₀v yr er₀ re
  refine ⟨e₀v,allOld,?_⟩
  intro D dr dv
  have out : ¬M.mem D U₀ := fun h=>dv (allOld D h dr)
  obtain ⟨red,neg⟩ := sharp D dr out
  refine ⟨out,red,neg,?_,fun κ ok tree=>out (allOrdinary D κ dr ok tree)⟩
  exact fun re=>dv (gh_norm_rud_signed_downward Z real idx words tv rud rv ev dr er re)

#print axioms gh_norm_anchored_hard_cut
end UltimateL.Intro.RankMarker
