import UltimateL_WoodinGHSectionBits

/-! Finite agreement at the exact response assignment is insufficient
at the uniform departure, even with both membership directions. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax
variable {w R A B C T H X Y D E L P Q S G F a b c d f g h i j k m n p q r s t u v x y z : M.Domain}
variable (hw : M.IsOmega w) (dc : Dc_d J w)

variable {α β U V W e o l B' C' D' E' F' G' H' R' S' V' b' c' d' g' k' s' u' v' x' y' z' : M.Domain}
variable {N W' Sx Sy Hy Hx θ I cy cx : M.Domain}

variable (tt : M.TransitiveSet T) (rt : Rd_closed_d T)
  (yh : Kh_counted_d w Y) (ty : M.TransitiveSet Y) (cy' : M.mem C Y)
  (top : GhHoldTable Z T w W P m F cx Sx Hx)
  (newNames : GhHoldRivalNewNames Z w C Y q y U W P Sx m F b i j A)
  (nh : Kh_counted_d w N) (hh : Kh_counted_d w h)
  (step : GhEchoArrow Z true w y C Y q A N q h) (bz : Rd_entry_d b z h)
  (zp : M.mem z P) (iw : M.mem i w) (vw : M.mem v W) (vn : M.mem v N)
  (put : Senv_update_d J z i v v') (yes : Ssat_d J W Sx P F m j v')

include hw tt rt yh ty cy' top newNames nh hh step bz zp iw vw vn put yes in
theorem gh_section_finite_failure (tc : M.TransitiveSet C) (rc : Rd_closed_d C) (wc : M.mem w C)
    (fin : Finite_d J w I) (sub : M.MemberSubset I w) :
    GhSectionFailure Z N h U W P Sx m F z i j (GhSectionMatch (M:=M) I z v) := by
  have map : GhHullMap Z w N C Y h :=
    ⟨ty,gh_thin_small Z hw yh,ty C cy',step.2.2.2.2.2.2.2.2.2.2,step.2.2.2.2.2.1⟩
  obtain ⟨wt,wt',space,_⟩ := gh_hold_contents Z top
  have fn := (gh_move_stable Z tt rt wt wt' space z zp).1
  have old := gh_section_finite_old Z hw map step.1 tc rc wc bz fn fin sub v
  exact gh_section_rival_failure Z hw tt rt yh ty cy' top newNames nh hh step bz zp iw vw vn put yes old
    (fun _ _ _ _ => ⟨Iff.rfl,Iff.rfl,Iff.rfl⟩)

#print axioms gh_section_finite_failure
end UltimateL.Intro.RankMarker
