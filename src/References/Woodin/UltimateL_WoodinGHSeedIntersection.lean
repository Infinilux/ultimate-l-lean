import UltimateL_WoodinGHSeedUltraLaw

/-! Construct the exact intersection in the source by rudimentary operations.
No powerset or collection axiom for the source is assumed. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax

variable {w R A B C T H X Y D E L P Q S G F a b c d f g h i j k m n p q r s t u v x y z : M.Domain}
variable (hw : M.IsOmega w) (dc : Dc_d J w)

variable {α β U V W e o l B' C' D' E' F' G' H' R' S' V' b' c' d' g' k' s' u' v' x' y' z' : M.Domain}
variable (map : GhHullMap Z w T B C f) (rc : Rd_closed_d C)
  (tt : M.TransitiveSet T) (rt : Rd_closed_d T)

variable {N Z₁ a' d₁ X' Y' P' Q' L' t' n' w' h' p' A' J' K' ξ η δ : M.Domain}

variable (seed : GhSeedPoint (M:=M) C f p s H)

include Z rc in
set_option maxHeartbeats 2800000 in
theorem gh_seed_intersection (pc : M.mem p C) (rc' : M.mem R C) :
    ∃ D, M.mem D C ∧ ∀ x, M.mem x D ↔ M.mem x p ∧ ∀ A, M.mem A R → M.mem x A := by
  obtain ⟨U,uc,cup⟩ := rc.union_l K pc rc'
  obtain ⟨E,ec,mem⟩ := rc.exists_l K .mem uc uc uc
  obtain ⟨P,pc',prod⟩ := rc.exists_l K .prod pc rc' pc
  obtain ⟨G,gc,sub⟩ := rc.exists_l K .diff pc' ec pc'
  obtain ⟨F,fc,rows⟩ := rc.exists_l K .fibers gc rc' gc
  obtain ⟨B,bc,bad⟩ := rc.exists_l K .union fc fc fc
  obtain ⟨D,dc',cut⟩ := rc.exists_l K .diff pc bc pc
  have read x A (xp : M.mem x p) (ar : M.mem A R) :
      Rd_entry_d x A G ↔ ¬ M.mem x A := by
    constructor
    · rintro ⟨t,pair,tg⟩ hit
      exact ((sub t).mp tg).2 ((mem t).mpr
        ⟨x,A,(cup x).mpr (.inl xp),(cup A).mpr (.inr ar),hit,pair⟩)
    intro miss
    obtain ⟨t,pair⟩ := J.total x A
    refine ⟨t,pair,(sub t).mpr ⟨(prod t).mpr ⟨x,A,xp,ar,pair⟩,?_⟩⟩
    intro mt
    obtain ⟨a,b,_,_,ab,pair'⟩ := (mem t).mp mt
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair pair'
    exact miss ab
  refine ⟨D,dc',fun x => (cut x).trans ?_⟩
  apply and_congr_right
  intro xp
  constructor
  · intro good A ar
    apply Classical.byContradiction
    intro no
    obtain ⟨Y,fiber⟩ := rd_fun_exists_l K .fiber G A G
    exact good ((bad x).mpr ⟨Y,(rows Y).mpr ⟨A,ar,fiber⟩,
        (fiber x).mpr ((read x A xp ar).mpr no)⟩)
  intro all xb
  obtain ⟨Y,yf,xy⟩ := (bad x).mp xb
  obtain ⟨A,ar,fiber⟩ := (rows Y).mp yf
  exact (read x A xp ar).mp ((fiber x).mp xy) (all A ar)

#print axioms gh_seed_intersection
end UltimateL.Intro.RankMarker
