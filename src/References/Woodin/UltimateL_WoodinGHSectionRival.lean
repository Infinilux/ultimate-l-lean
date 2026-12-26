import UltimateL_WoodinGHSectionOld

/-! At the uniform rival departure an old-parameter section through an
actual success also contains an actual failure. The two rows below are
read in the very same top evaluation, with the same parent assignment,
slot and child. -/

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

def GhSectionFailure (N h U W P Sx m F z i j : M.Domain) (test : M.Domain → Prop) : Prop :=
  ∃ u t a, M.mem u U ∧ Rd_entry_d u t h ∧ M.mem t W ∧ M.mem t N ∧ test t ∧
    M.mem a P ∧ Senv_update_d J z i t a ∧
    ∀ c, Senv_update_d J z i t c → ¬ Ssat_d J W Sx P F m j c

include hw in
set_option maxHeartbeats 2400000 in
theorem gh_section_failure
    (map : GhHullMap Z w N C Y h) (tt : M.TransitiveSet T) (rt : Rd_closed_d T)
    (top : GhHoldTable Z T w W P m F cx Sx Hx)
    (zp : M.mem z P) (iw : M.mem i w)
    (vw : M.mem v W) (vn : M.mem v N)
    (put : Senv_update_d J z i v v') (yes : Ssat_d J W Sx P F m j v')
    (fresh : ∀ t a, M.mem t W → Senv_update_d J z i t a → Ssat_d J W Sx P F m j a →
      GhEchoNewMember (M:=M) N h U W t)
    {test : M.Domain → Prop} (old : GhSectionOld (M:=M) Y N h W test) (hit : test v) :
    GhSectionFailure Z N h U W P Sx m F z i j test := by
  obtain ⟨_,uw,meet,_⟩ := fresh v v' vw put yes
  obtain ⟨u,t,uu,ut,tw,tn,pass⟩ := gh_section_representative Z hw map uw meet old vn vw hit
  obtain ⟨wt,wt',space,_⟩ := gh_hold_contents Z top
  have stable := gh_move_stable Z tt rt wt wt' space
  obtain ⟨a,up,_⟩ := senv_update_exists_l J Z (stable z zp).1 iw tw
  refine ⟨u,t,a,uu,ut,tw,tn,pass,(stable z zp).2 i iw t tw a up,up,?_⟩
  intro c upd sat
  obtain ⟨_,_,_,outside⟩ := fresh t c tw upd sat
  exact outside u ut

/- The hypotheses are the outputs of the uniform rival competition
at a particular successful response, with the extra case v ∈ N. -/
include hw in
theorem gh_section_rival_failure
    (tt : M.TransitiveSet T) (rt : Rd_closed_d T)
    (yh : Kh_counted_d w Y) (ty : M.TransitiveSet Y) (cy' : M.mem C Y)
    (top : GhHoldTable Z T w W P m F cx Sx Hx)
    (newNames : GhHoldRivalNewNames Z w C Y q y U W P Sx m F b i j A)
    (nh : Kh_counted_d w N) (hh : Kh_counted_d w h)
    (step : GhEchoArrow Z true w y C Y q A N q h) (bz : Rd_entry_d b z h)
    (zp : M.mem z P) (iw : M.mem i w) (vw : M.mem v W) (vn : M.mem v N)
    (put : Senv_update_d J z i v v') (yes : Ssat_d J W Sx P F m j v')
    {test : M.Domain → Prop} (old : GhSectionOld (M:=M) Y N h W test) (hit : test v) :
    GhSectionFailure Z N h U W P Sx m F z i j test := by
  have map : GhHullMap Z w N C Y h :=
    ⟨ty,gh_thin_small Z hw yh,ty C cy',step.2.2.2.2.2.2.2.2.2.2,step.2.2.2.2.2.1⟩
  exact gh_section_failure Z hw map tt rt top zp iw vw vn put yes
    (fun t c tw up ok => (newNames N h z nh hh step bz t c tw up ok).1) old hit

theorem gh_section_not_sound {test : M.Domain → Prop}
    (bad : GhSectionFailure Z N h U W P Sx m F z i j test) :
    ¬ (∀ t, M.mem t N → M.mem t W → test t →
      ∃ a, Senv_update_d J z i t a ∧ Ssat_d J W Sx P F m j a) := by
  obtain ⟨_,t,_,_,_,tw,tn,pass,_,_,no⟩ := bad
  intro sound
  obtain ⟨a,up,hit⟩ := sound t tn tw pass
  exact no a up hit

#print axioms gh_section_failure
#print axioms gh_section_rival_failure
#print axioms gh_section_not_sound
end UltimateL.Intro.RankMarker
