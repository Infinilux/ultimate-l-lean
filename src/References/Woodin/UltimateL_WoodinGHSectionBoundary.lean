import UltimateL_WoodinGHSectionRealCell

/-! Boundary behaviour at an actual successful Baire witness.
Stay on the same arrow and keep the old assignment, write position,
child and top table fixed as the prefix length varies. -/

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

set_option maxHeartbeats 3200000 in
theorem gh_section_real_boundary (real : Baire_d J w R) (xr : M.mem x R)
    (tc : M.TransitiveSet C) (rc : Rd_closed_d C) (base : GhCutFrame Z C w q x α V E')
    (tt : M.TransitiveSet T) (rt : Rd_closed_d T) (inside : ∀ a, Kh_counted_d w a → M.mem a T)
    (frame : GhCutFrame Z T w q x α W P) (top : GhHoldTable Z T w W P m F cx Sx Hx)
    (newNames : GhHoldRivalNewNames Z w C Y q y U W P Sx m F b i j A)
    (nh : Kh_counted_d w N) (hh : Kh_counted_d w h)
    (step : GhEchoArrow Z true w y C Y q A N q h) (bz : Rd_entry_d b z h)
    (zp : M.mem z P) (iw : M.mem i w)
    (vr : M.mem v R) (hit : GhSectionTrue Z W P Sx m F z i j v)
    (fin : Finite_d J w Q) (cell : GhFiniteProbeCell (M:=M) W Q B v) :
    ∀ n, M.mem n w → ∃ t, M.mem t R ∧ M.mem t C ∧ Rd_entry_d t t h ∧ t ≠ v ∧
      GhSectionDigits (M:=M) n v t ∧ GhFiniteProbeCell (M:=M) W Q B t ∧
      ¬ GhSectionTrue Z W P Sx m F z i j t ∧
      ∃ a, M.mem a P ∧ Senv_update_d J z i t a ∧ ¬ Ssat_d J W Sx P F m j a := by
  obtain ⟨_,_,_,_,_,_,wc,xc,_⟩ := base
  obtain ⟨_,_,wt,rank,_⟩ := gh_hold_domain Z frame
  intro n nw
  obtain ⟨t,ct,tr,digits,other,_⟩ :=
    gh_section_real_cell Z real tc rc wc xc xr vr tt rt inside rank wt fin cell nw
  have fixed := step.2.2.2.2.2.2.2.2.2.2 t ct
  have miss := gh_section_image_excluded Z newNames nh hh step bz fixed
  obtain ⟨a,ap,up,no,_⟩ := gh_section_image_failure Z tt rt top newNames nh hh step bz zp iw fixed other.1
  exact ⟨t,tr,ct,fixed,fun eq => miss (eq.symm ▸ hit),digits,other,miss,a,ap,up,no⟩

set_option maxHeartbeats 3900000 in
/-- The actual positive column cannot be open at this witness, even
relative to full reals in this particular finite cell. The name of
the witness and the column are chosen before the prefix length. -/
theorem gh_section_real_column (real : Baire_d J w R) (xr : M.mem x R)
    (tc : M.TransitiveSet C) (rc : Rd_closed_d C) (base : GhCutFrame Z C w q x α V E')
    (graph : GhSectionGraph Z w R f g E T D) (inside : ∀ a, Kh_counted_d w a → M.mem a T)
    (frame : GhCutFrame Z T w q x α W P) (top : GhHoldTable Z T w W P m F cx Sx Hx)
    (newNames : GhHoldRivalNewNames Z w C Y q y U W P Sx m F b i j A)
    (nh : Kh_counted_d w N) (hh : Kh_counted_d w h)
    (step : GhEchoArrow Z true w y C Y q A N q h) (bz : Rd_entry_d b z h)
    (zp : M.mem z P) (iw : M.mem i w) (jm : M.mem j m)
    (vr : M.mem v R) (hit : GhSectionTrue Z W P Sx m F z i j v) :
    ∃ c p, GhSectionColumn Z w R f g E D W P Sx m F z i j c ∧ M.mem p R ∧
      Rd_entry_d p v D ∧ GhSectionBit (M:=M) w f g E p c ∧
      ∀ Q B, Finite_d J w Q → GhFiniteProbeCell (M:=M) W Q B v → ∀ n, M.mem n w →
        ∃ t r, M.mem t R ∧ Rd_entry_d t t h ∧ GhSectionDigits (M:=M) n v t ∧
          GhFiniteProbeCell (M:=M) W Q B t ∧ M.mem r R ∧ Rd_entry_d r t D ∧
          ¬ GhSectionBit (M:=M) w f g E r c := by
  have tt := graph.transitive
  obtain ⟨_,_,_,lim,lev⟩ := graph.level
  have rt := plain_jensen_limit_rud Z lim lev
  obtain ⟨c,col⟩ := gh_section_column Z graph top zp iw jm
  obtain ⟨p,pr,pv⟩ := graph.onto v (tt W top.2.1 v hit.1)
  refine ⟨c,p,col,pr,pv,(col.2 p v pv).mpr hit,?_⟩
  intro Q B fin cell n nw
  obtain ⟨t,tr,_,fix,_,digits,other,miss,_⟩ := gh_section_real_boundary Z real xr tc rc base
    tt rt inside frame top newNames nh hh step bz zp iw vr hit fin cell n nw
  obtain ⟨r,rr,rt'⟩ := graph.onto t (tt W top.2.1 t other.1)
  exact ⟨t,r,tr,fix,digits,other,rr,rt',fun bit => miss ((col.2 r t rt').mp bit)⟩

#print axioms gh_section_real_boundary
#print axioms gh_section_real_column
end UltimateL.Intro.RankMarker
