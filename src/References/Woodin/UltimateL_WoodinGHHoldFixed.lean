import UltimateL_WoodinGHHoldRepeat

/-! A map fixing a set and every element of it fixes each subset already
in its source. Both the forward and backward implications use the fixed set. -/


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

include hw map tt in
theorem gh_hold_fixed (bb : Rd_entry_d B B f) (vv : Rd_entry_d v v' f) :
    (M.MemberSubset v B ↔ M.MemberSubset v' B) ∧ (M.MemberSubset v B → v = v') := by
  obtain ⟨d,R,d',R',mc,mt,emb⟩ := map.2.2.2.2
  have sub := emb.subset_l Z hw map.1 tt mc mt vv bb
  refine ⟨sub,?_⟩
  intro vb
  apply Z.1.eq_of_same_members v v'
  intro z
  by_cases zb : M.mem z B
  · exact emb.member_l J Z hw mc mt (map.2.2.2.1 z zb) vv
  exact iff_of_false (fun h => zb (vb z h)) (fun h => zb (sub.mp vb z h))

include hw map rc tt rt in
theorem gh_hold_identical (src : GhHoldTable Z C w V E m F c S H)
    (rows : GhHoldTransfer Z f m F V S E W S' E') (vw : Rd_entry_d V W f)
    (jm : M.mem j m) (ii : Rd_entry_d i i f) (uu : Rd_entry_d u u f)
    (bb : Rd_entry_d B B f) (vb : M.MemberSubset v B)
    (vv : M.mem v V) (up : Senv_update_d J u i v b) (hit : Ssat_d J V S E F m j b) :
    Rd_entry_d v v f ∧ Rd_entry_d b b f ∧ M.mem v W ∧ Ssat_d J W S' E' F m j b := by
  obtain ⟨v',b',fv,fb,vw',upd,sat⟩ :=
    gh_hold_witness Z hw map rc tt rt src rows vw jm ii uu vv up hit
  obtain rfl := (gh_hold_fixed Z hw map tt bb fv).2 vb
  obtain rfl := senv_update_unique_l J Z.1 up upd
  exact ⟨fv,fb,vw',sat⟩

#print axioms gh_hold_fixed
#print axioms gh_hold_identical
end UltimateL.Intro.RankMarker
