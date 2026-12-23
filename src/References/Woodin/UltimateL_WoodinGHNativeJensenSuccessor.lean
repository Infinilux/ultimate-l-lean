import UltimateL_WoodinGHNativeCarrierAsMember
import UltimateL_WoodinGHRealCollection

/-! Exact relative Jensen succession from a genuinely presented rudimentary closure.
The model's successor level already includes the original seed as a subset:
no extra seed-adjunction or ordinal naming hypothesis belongs to this bridge. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
include Z

/-- Tag a genuine displayed closure with exactly the right internal Jensen index,
not with an external counter and not with a surrogate closure predicate. -/
theorem gh_ja_successor_eq_rd_closure {S β γ T U C : M.Domain}
    (lo : Ja_d S β T) (step : M.SuccessorOf γ β)
    (base : M.SuccessorOf U T) :
    Ja_d S γ C ↔ Rd_closure_d U C := by
  have zk := ZF.models_kpi_l Z
  constructor
  · intro hi
    obtain ⟨V, hv, hc⟩ := ja_successor_l S zk lo.1 step lo.2 hi.2
    have ve := Structure.SuccessorOf.eq Z.1 hv base
    exact ve ▸ hc
  · intro hc
    obtain ⟨C', lv⟩ := ja_value_exists_l S zk γ
    have cs : Jh_step_d T C := ⟨U, base, hc⟩
    have ce := jh_step_unique_l zk (ja_successor_l S zk lo.1 step lo.2 lv) cs
    exact ⟨KP.successor_isOrdinal K lo.1 step, ce ▸ lv⟩

/-- A nonzero limit bound does not obstruct the internal next index. -/
theorem gh_native_jensen_index_below {β γ θ : M.Domain} (lim : M.IsLimitOrdinal θ)
    (bt : M.mem β θ) (step : M.SuccessorOf γ β) : M.mem γ θ := by
  obtain ⟨η, hη, bη⟩ := lim.2.2 β bt
  have so := KP.successor_isOrdinal K (lim.1.mem bt) step
  rcases KP.ordinal_trichotomy_l K so (lim.1.mem hη) with eq | se | es
  · exact eq.symm ▸ hη
  · exact lim.1.transitive η hη γ se
  · rcases (step η).mp es with eb | eq
    · exact lim.1.wellOrder.linear.irrefl β bt
        (lim.1.wellOrder.linear.trans β bt η hη β bt bη eb) |>.elim
    · have eq' := Z.1.eq_of_same_members η β eq
      exact lim.1.wellOrder.linear.irrefl β bt (eq' ▸ bη) |>.elim

variable {w R θ f g S β T : M.Domain}

/-- A closure construction receiving a native presentation of its enlarged base
can be used verbatim. The named output contains the true predecessor layer.
Neither membership of the seed nor a real name for \(\beta\) is an input. -/
theorem gh_presented_relative_jensen_successor
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (idx : Kc_index_d J w f g) (bt : M.mem β θ) (lo : Ja_d S β T)
    (old : GhNativeCarrier Z w R θ f g T)
    (hull : ∀ U, GhNativeCarrier Z w R θ f g U →
      ∃ C, Rd_closure_d U C ∧ GhNativeCarrier Z w R θ f g C) :
    ∃ γ C, M.SuccessorOf γ β ∧ M.mem γ θ ∧ Ja_d S γ C ∧
      M.mem T C ∧ M.MemberSubset T C ∧ M.MemberSubset S C ∧
      GhNativeCarrier Z w R θ f g C := by
  obtain ⟨U, presU, law⟩ := gh_presented_adjoin_carrier_as_member Z real ad dc th idx old
  have base : M.SuccessorOf U T := fun x => (law x).trans (or_congr_right
    ⟨fun he => he ▸ (fun _ => Iff.rfl), Z.1.eq_of_same_members _ _⟩)
  obtain ⟨C, clo, presC⟩ := hull U presU
  obtain ⟨γ, _, step⟩ := KP.ordinal_successor_l K lo.1
  have hi := (gh_ja_successor_eq_rd_closure Z lo step base).mpr clo
  have spec := jh_step_spec_l (ZF.models_kpi_l Z) (show Jh_step_d T C from ⟨U,base,clo⟩)
  exact ⟨γ,C,step,gh_native_jensen_index_below Z (gh_theta_limit Z real th) bt step,hi,
    spec.2.2,spec.2.1,ja_seed_l S (ZF.models_kpi_l Z) hi.2,presC⟩

/-- The predecessor layer appears as an actual named value. In any exact input
naming, every real name of that layer has precisely its true membership column.
This does not assert pointwise readiness or a preserved ordinal definition. -/
theorem gh_native_jensen_predecessor_name {γ C : M.Domain}
    (lo : Ja_d S β T) (hi : Ja_d S γ C) (step : M.SuccessorOf γ β)
    {P F : M.Domain} (wf : Wc_map_d R P C F)
    (edge : ∀ a b z y, Rd_entry_d a z F → Rd_entry_d b y F →
      (Rd_entry_d a b P ↔ M.mem z y)) :
    ∃ t, M.mem t R ∧ Rd_entry_d t T F ∧
      ∀ a z, Rd_entry_d a z F → (Rd_entry_d a t P ↔ M.mem z T) := by
  have tc := ja_mem_l S (ZF.models_kpi_l Z) step.predecessor_mem lo.2 hi.2
  obtain ⟨t,tr,tv⟩ := wf.onto T tc
  exact ⟨t,tr,tv,fun a z av => edge a t z T av tv⟩

#print axioms gh_ja_successor_eq_rd_closure
#print axioms gh_native_jensen_index_below
#print axioms gh_presented_relative_jensen_successor
#print axioms gh_native_jensen_predecessor_name
end UltimateL.Intro.RankMarker
