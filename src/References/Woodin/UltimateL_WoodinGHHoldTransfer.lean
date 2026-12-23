import UltimateL_WoodinGHHoldRows

/-! This relation compares the actual two evaluators. It allows
assignments to move and uses the whole internal program domain. -/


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

def GhHoldTransfer (f m F V S E W S' E' : M.Domain) : Prop :=
  ∀ k, M.mem k m → ∀ g, M.mem g E → ∀ g', Rd_entry_d g g' f →
    M.mem g' E' ∧ (Ssat_d J V S E F m k g ↔ Ssat_d J W S' E' F m k g')

include hw map rc tt rt in
theorem gh_hold_transfer (tb : M.TransitiveSet B) (rb : Rd_closed_d B) (wb : M.mem w B)
    (src : GhHoldTable Z C w V E m F c S H)
    (dst : GhHoldTable Z T w W E' m F c' S' H') (vw : Rd_entry_d V W f) :
    GhHoldTransfer Z f m F V S E W S' E' :=
  fun _ km _ ge _ gg => gh_hold_row Z hw map rc tt rt tb rb wb src dst vw km ge gg

theorem gh_hold_pullback (src : GhHoldTable Z C w V E m F c S H)
    (dst : GhHoldTable Z T w W E' m F c' S' H')
    (rows : GhHoldTransfer Z f m F V S E W S' E')
    (rd : Rd_entry_d r d F) (op : Sop_d J 3 d i j)
    (ue : M.mem u E) (uu : Rd_entry_d u u' f) :
    (∃ v b, M.mem v V ∧ Senv_update_d J u i v b ∧ Ssat_d J V S E F m j b) ↔
    (∃ v b, M.mem v W ∧ Senv_update_d J u' i v b ∧ Ssat_d J W S' E' F m j b) := by
  obtain ⟨_,_,_,pr,_,ev⟩ := gh_hold_contents Z src
  obtain ⟨_,_,_,_,_,ev'⟩ := gh_hold_contents Z dst
  have rm := (pr.2.1.2.2 r).mpr ⟨d,rd⟩
  obtain ⟨mem,read⟩ := rows r rm u ue u' uu
  exact (ssat_exists_l J Z pr ev rd op ue).symm.trans
    (read.trans (ssat_exists_l J Z pr ev' rd op mem))

theorem gh_hold_sat_mem (pr : Sfm_d J w m F) (ev : Seval_d J V S E F m H)
    (km : M.mem k m) (sat : Ssat_d J V S E F m k g) : M.mem g E := by
  obtain ⟨d,kd⟩ := (pr.2.1.2.2 k).mp km
  obtain ⟨L,kl⟩ := (ev.1.2.2 k).mp km
  exact ((seval_row_l J Z pr ev kd kl g).mp ((ssat_value_l J Z ev kl g).mp sat)).1

#print axioms gh_hold_transfer
#print axioms gh_hold_pullback
#print axioms gh_hold_sat_mem
end UltimateL.Intro.RankMarker
