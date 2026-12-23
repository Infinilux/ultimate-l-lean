import UltimateL_WoodinGHSeedField

/-! The trace is a relative ultrafilter. No large set can have a source injection
into a pointwise fixed set which is itself fixed. -/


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

include hw map rc tt seed in
set_option maxHeartbeats 2600000 in
theorem gh_seed_ultra : ∃ X, Source_d C p X ∧ Rel_ultra_d p X H := by
  have old := seed
  obtain ⟨p',pc,pp,sp,_,tr⟩ := old
  obtain ⟨X,field,algebra⟩ := source_field_exists_l K rc pc
  have adm : M.MemberSubset H X := fun A ah => (field A).mpr
    ⟨((tr A).mp ah).1,((tr A).mp ah).2.1⟩
  refine ⟨X,field,algebra,⟨fun A ah => ((tr A).mp ah).2.1,
    (tr p).mpr ⟨pc,fun _ h => h,p',pp,sp⟩,?_⟩,adm,?_,fun _ ah => gh_seed_proper Z hw map tt seed ah,?_⟩
  · intro A D ah dh
    obtain ⟨E,ex,meet⟩ := algebra.inter A D (adm A ah) (adm D dh)
    exact ⟨E,gh_seed_meet Z hw map tt seed ah dh ((field E).mp ex).1 meet,
      fun a ae => ((meet a).mp ae).1,fun a ae => ((meet a).mp ae).2⟩
  · intro A D ah dx sub
    obtain ⟨_,_,A',aa,sa⟩ := (tr A).mp ah
    obtain ⟨dc',dp⟩ := (field D).mp dx
    obtain ⟨c,R,c',R',mc,mt,emb⟩ := map.2.2.2.2
    obtain ⟨D',_,dd⟩ := emb.1.1.2.2 D dc'
    exact (tr D).mpr ⟨dc',dp,D',dd,(emb.subset_l Z hw map.1 tt mc mt aa dd).mp sub s sa⟩
  intro A D ax dx cut
  obtain ⟨ac,ap⟩ := (field A).mp ax
  exact gh_seed_decides Z hw map tt seed ac ap ((field D).mp dx).1 cut

include hw map tt seed in
theorem gh_seed_no_small (ah : M.mem A H) (dd : Rd_entry_d D D f)
    (fixed : ∀ i, M.mem i D → Rd_entry_d i i f) (ec : M.mem e C) :
    ¬ M.IsSetInjectionFromTo J e A D := by
  intro inj
  obtain ⟨_,_,_,_,out,tr⟩ := seed
  obtain ⟨ac,_,A',aa,sa⟩ := (tr A).mp ah
  obtain ⟨a,ha,as'⟩ := gh_step_onto Z hw map tt aa dd fixed ec inj s sa
  exact out a (map.1 A ac a ha) as'

#print axioms gh_seed_ultra
#print axioms gh_seed_no_small
end UltimateL.Intro.RankMarker
