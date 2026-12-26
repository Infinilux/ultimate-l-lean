import UltimateL_WoodinGHReadyHullTraceBound
import UltimateL_WoodinGHExitBound

/-! The real elementary hull is the union of one internal omega
sequence of real-named stages. A varying ordinal bound for each stage
suffices at the first failing union length, without choosing any real
or assuming the whole real-containing hull is small. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhStageOrdinalBound / ghStageOrdinalBound_m (R Q i b) in M :=
  ⟪∀ F a y, rd_entry0_sat_l(i,F,Q) → a ∈ R → rd_entry0_sat_l(a,y,F) →
    KP.ord0_native_sat_l(y) → y ∈ b⟫

set_option maxHeartbeats 950000 in
theorem gh_hull_uniform_finite_stage_bound {w R θ κ Q : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (th : Theta J R θ) (ok : M.IsOrdinal κ) (wk : M.mem w κ)
    (small : ∀ t, M.mem t κ → GhUnionClosed Z w R θ t)
    (bad : ¬ GhUnionClosed Z w R θ κ)
    (each : ∀ i, M.mem i w → ∃ b, M.mem b κ ∧ GhStageOrdinalBound (M := M) R Q i b) :
    ∃ b, M.mem b κ ∧ ∀ i, M.mem i w → GhStageOrdinalBound (M := M) R Q i b := by
  obtainₛ (point) G,gf,read := ⟪i ∈ w ↦ b ∈ κ | b ∈ κ ∧ GhStageOrdinalBound(R,Q,i,b) ∧
    ∀ c ∈ b, ¬ GhStageOrdinalBound(R,Q,i,c)⟫ using J
  case total =>
    intro i iw
    obtain ⟨b,bk,ib⟩ := each i iw
    obtainₛ D,d := ⟪b ∈ κ | GhStageOrdinalBound(R,Q,i,b)⟫
    obtain ⟨e,ed,min⟩ := KP.mem_minimal_exists_d K ⟨b,(d b).mpr ⟨bk,ib⟩⟩
    obtain ⟨ek,ie⟩ := (d e).mp ed
    have em c (ce : M.mem c e) (ic : GhStageOrdinalBound (M := M) R Q i c) :
        False := min c ((d c).mpr ⟨ok.transitive e ek c ce,ic⟩) ce
    exact ⟨e,ek,ie,em⟩
  case unique =>
    rintro i _ e c ⟨ek,ie,em⟩ ⟨ck,ic,cm⟩
    rcases KP.ordinal_trichotomy_l K (ok.mem ek) (ok.mem ck) with eq|lt|lt
    · exact eq
    · exact (cm e lt ie).elim
    · exact (em c lt ic).elim
  obtain ⟨b,bk,gb⟩ := gh_exit_short_bound Z real ad dc th ok small bad wk gf
  refine ⟨b,bk,?_⟩
  intro i iw F a y iF ar ay oy
  obtain ⟨c,ck,ic⟩ := gf.2.2 i iw
  have cb := gb i c ic
  exact (ok.mem bk).transitive c cb y
    (((read i c).mp ic).2.2.1 F a y iF ar ay oy)

/-- A ready collapsed witness lies below the first failing union ordinal
if its ordinal images occur at a finite hull stage, and the ordinal
outputs at each stage (possibly under different bounds) are bounded
below that first failure. Only the actual stage table is used. -/
theorem gh_ready_below_exit_of_finite_stage_bounds {w R θ κ Q β S T U j : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (th : Theta J R θ) (ok : M.IsOrdinal κ) (wk : M.mem w κ)
    (card : M.IsCardinal J κ)
    (small : ∀ t, M.mem t κ → GhUnionClosed Z w R θ t)
    (bad : ¬ GhUnionClosed Z w R θ κ)
    (lev : Ja_d S β T) (tr : M.TransitiveSet T)
    (st : M.mem S T) (ready : GhReadyAt (M := M) S T st)
    (jF : M.IsSetInjectionFromTo J j T U)
    (ordinal : ∀ a y, M.mem a T → M.IsOrdinal a → Rd_entry_d a y j → M.IsOrdinal y)
    (stages : ∀ a y, M.mem a T → M.IsOrdinal a → Rd_entry_d a y j →
      ∃ i, M.mem i w ∧ ∃ F, Rd_entry_d i F Q ∧ ∃ r, M.mem r R ∧ Rd_entry_d r y F)
    (each : ∀ i, M.mem i w → ∃ b, M.mem b κ ∧ GhStageOrdinalBound (M := M) R Q i b) :
    M.mem β κ := by
  obtain ⟨b,bk,bound⟩ :=
    gh_hull_uniform_finite_stage_bound Z real ad dc th ok wk small bad each
  have lim : ∀ a y, M.mem a T → M.IsOrdinal a → Rd_entry_d a y j → M.mem y b := by
    intro a y at' oa ay
    obtain ⟨i,iw,F,iF,r,rr,ry⟩ := stages a y at' oa ay
    exact bound i iw F r y iF rr ry ((KP.ord0_iff_l K).mpr (ordinal a y at' oa ay))
  exact gh_ready_hull_below_cardinal_of_trace Z lev tr st ready jF lim
    (ZF.exists_inclusionInjection Z J (fun _ h => h)) bk card

#print axioms gh_hull_uniform_finite_stage_bound
#print axioms gh_ready_below_exit_of_finite_stage_bounds
end UltimateL.Intro.RankMarker
