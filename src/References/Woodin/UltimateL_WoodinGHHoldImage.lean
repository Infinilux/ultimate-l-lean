import UltimateL_WoodinGHHoldTransfer

/-! A specific witness and updated assignment go forward together.
If the updated assignment stays put, its value at the changed coordinate
must also stay put. -/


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

include hw map rc tt rt in
set_option maxHeartbeats 2600000 in
theorem gh_hold_witness (src : GhHoldTable Z C w V E m F c S H)
    (rows : GhHoldTransfer Z f m F V S E W S' E') (vw : Rd_entry_d V W f)
    (jm : M.mem j m) (ii : Rd_entry_d i i f) (uu : Rd_entry_d u u' f)
    (vv : M.mem v V) (up : Senv_update_d J u i v b) (hit : Ssat_d J V S E F m j b) :
    ∃ v' b', Rd_entry_d v v' f ∧ Rd_entry_d b b' f ∧ M.mem v' W ∧
      Senv_update_d J u' i v' b' ∧ Ssat_d J W S' E' F m j b' := by
  obtain ⟨_,vc,space,pr,_,ev⟩ := gh_hold_contents Z src
  have be := gh_hold_sat_mem Z pr ev jm hit
  obtain ⟨d,R,d',R',u₀,u₁,emb⟩ := map.2.2.2.2
  obtain ⟨v',_,fv⟩ := emb.1.1.2.2 v (map.1 V vc v vv)
  obtain ⟨b',_,fb⟩ := emb.1.1.2.2 b (map.1 E space.1 b be)
  exact ⟨v',b',fv,fb,(emb.member_l J Z hw u₀ u₁ fv vw).mp vv,
    (gh_hold_update Z hw map rc tt rt uu ii fv fb).mp up,(rows j jm b be b' fb).2.mp hit⟩

include hw map rc tt rt in
theorem gh_hold_displace (src : GhHoldTable Z C w V E m F c S H)
    (rows : GhHoldTransfer Z f m F V S E W S' E') (vw : Rd_entry_d V W f)
    (jm : M.mem j m) (ii : Rd_entry_d i i f) (uu : Rd_entry_d u u f)
    (vv : M.mem v V) (up : Senv_update_d J u i v b) (hit : Ssat_d J V S E F m j b)
    (absent : ∀ z, M.mem z V → ∀ b', Senv_update_d J u i z b' → ¬Ssat_d J W S' E' F m j b') :
    ∃ v' b', Rd_entry_d v v' f ∧ Rd_entry_d b b' f ∧ M.mem v' W ∧ ¬ M.mem v' V ∧
      v' ≠ v ∧ b' ≠ b ∧ Senv_update_d J u i v' b' ∧ Ssat_d J W S' E' F m j b' := by
  obtain ⟨v',b',fv,fb,vw',upd,sat⟩ :=
    gh_hold_witness Z hw map rc tt rt src rows vw jm ii uu vv up hit
  have nv : ¬ M.mem v' V := fun h => absent v' h b' upd sat
  refine ⟨v',b',fv,fb,vw',nv,fun e => nv (e.symm ▸ vv),?_,upd,sat⟩
  intro eq
  subst b'
  exact absent v vv b up sat

#print axioms gh_hold_witness
#print axioms gh_hold_displace
end UltimateL.Intro.RankMarker
