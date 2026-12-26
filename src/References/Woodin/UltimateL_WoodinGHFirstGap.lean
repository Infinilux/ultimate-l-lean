import UltimateL_WoodinGHRankRecursion
import UltimateL_WoodinGHConeBound

/-! The new-label stages are disjoint, and some stage is empty
strictly below Θ. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded
variable {ω R θ F a b t u T H κ : M.Domain} (real : Baire_d J ω R)
    (tags : GhTags (M := M) R a b t u)

variable (seq : M.IsRecursiveSequence J (GhNewLabels Z ω R F a b t T) H θ)

theorem gh_stage_restrict {L i z j} (cut : M.IsRestrictionOf J L H i) :
    GhAtStage (M := M) L z j ↔ M.mem j i ∧ GhAtStage (M := M) H z j := by
  constructor
  · rintro ⟨Y,jy,zy⟩
    exact ⟨((cut.2 j Y).mp jy).1,Y,((cut.2 j Y).mp jy).2,zy⟩
  · rintro ⟨ji,Y,jy,zy⟩
    exact ⟨Y,(cut.2 j Y).mpr ⟨ji,jy⟩,zy⟩

include seq in
theorem gh_stage_step {i} (it : M.mem i θ) :
    ∃ L, M.IsRestrictionOf J L H i ∧ M.IsDomainOf J i L ∧
      ∀ z, GhAtStage (M := M) H z i ↔ M.mem z R ∧
        (¬ ∃ j, GhAtStage (M := M) L z j) ∧ GhEnabled Z ω R F a b t T L z := by
  obtain ⟨Y,iy⟩ := (seq.1.2.2 i).mp it
  obtain ⟨L,cut,law⟩ := seq.2 i it Y iy
  refine ⟨L,cut,?_,fun z => Iff.trans ?_ (law z)⟩
  · intro j
    constructor
    · intro ji
      obtain ⟨X,jx⟩ := (seq.1.2.2 j).mp (seq.1.1.transitive i it j ji)
      exact ⟨X,(cut.2 j X).mpr ⟨ji,jx⟩⟩
    · rintro ⟨X,jx⟩
      exact ((cut.2 j X).mp jx).1
  · exact ⟨fun ⟨X,ix,zx⟩ => (seq.1.2.1.2 i X Y ix iy) ▸ zx,fun zy => ⟨Y,iy,zy⟩⟩

include seq in
theorem gh_label_stage_unique {z i j} (h : GhAtStage (M := M) H z i)
    (k : GhAtStage (M := M) H z j) : i = j := by
  have bound {l} (hl : GhAtStage (M := M) H z l) : M.mem l θ :=
    (seq.1.2.2 l).mpr (let ⟨X,lx,_⟩ := hl; ⟨X,lx⟩)
  rcases KP.ordinal_trichotomy_l K (seq.1.1.mem (bound h)) (seq.1.1.mem (bound k))
      with eq | ij | ji
  · exact eq
  · obtain ⟨L,cut,_,law⟩ := gh_stage_step Z seq (bound k)
    exact (((law z).mp k).2.1 ⟨i,(gh_stage_restrict Z cut).mpr ⟨ij,h⟩⟩).elim
  · obtain ⟨L,cut,_,law⟩ := gh_stage_step Z seq (bound h)
    exact (((law z).mp h).2.1 ⟨j,(gh_stage_restrict Z cut).mpr ⟨ji,k⟩⟩).elim

def GhGap (R H κ : M.Domain) : Prop :=
  (¬ ∃ x, M.mem x R ∧ GhAtStage (M := M) H x κ) ∧
    ∀ i, M.mem i κ → ∃ x, M.mem x R ∧ GhAtStage (M := M) H x i

include seq in
theorem gh_first_gap (th : Theta J R θ) :
    ∃ κ, M.mem κ θ ∧ GhGap (M := M) R H κ := by
  obtainₛ B,bx := ⟪i ∈ θ | ¬ ∃ x ∈ R, GhAtStage(H,x,i)⟫
  have ne : ∃ i, M.mem i B := by
    apply Classical.byContradiction
    intro no
    obtain ⟨G,g⟩ := gh_prior_exists Z R H θ
    apply gh_no_real_hit Z (D := G) th
    · intro i it
      have hit : ∃ x, M.mem x R ∧ GhAtStage (M := M) H x i :=
        Classical.byContradiction fun bad => no ⟨i,(bx i).mpr ⟨it,bad⟩⟩
      obtain ⟨x,xr,h⟩ := hit
      exact ⟨x,xr,(gh_prior_read Z g).mpr ⟨xr,it,h⟩⟩
    · intro x i j xi xj
      exact gh_label_stage_unique Z seq ((gh_prior_read Z g).mp xi).2.2 ((gh_prior_read Z g).mp xj).2.2
  obtain ⟨k,kb,min⟩ := KP.mem_minimal_exists_d K ne
  obtain ⟨kt,none⟩ := (bx k).mp kb
  exact ⟨k,kt,none,fun i ik => Classical.byContradiction fun h =>
    min i ((bx i).mpr ⟨th.1.transitive k kt i ik,h⟩) ik⟩

#print axioms gh_stage_restrict
#print axioms gh_stage_step
#print axioms gh_label_stage_unique
#print axioms gh_first_gap
end UltimateL.Intro.RankMarker
