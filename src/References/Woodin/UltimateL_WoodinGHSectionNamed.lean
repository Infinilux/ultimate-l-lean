import UltimateL_WoodinGHSectionCounterpoint
import UltimateL_WoodinGHHoldRivalFiniteProbes

/-! The representative, the old assignment and the probes may all
move. Only their images under this one reply are used. No membership
of the original successful witness in the reply is required. -/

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

variable {Q₀ B₀ : M.Domain}

def GhSectionTrue (W P Sx m F z i j t : M.Domain) : Prop :=
  M.mem t W ∧ ∃ a, Senv_update_d J z i t a ∧ Ssat_d J W Sx P F m j a

theorem gh_section_image_excluded
    (newNames : GhHoldRivalNewNames Z w C Y q y U W P Sx m F b i j A)
    (nh : Kh_counted_d w N) (hh : Kh_counted_d w h)
    (step : GhEchoArrow Z true w y C Y q A N q h) (bz : Rd_entry_d b z h)
    (ut : Rd_entry_d u t h) :
    ¬ GhSectionTrue Z W P Sx m F z i j t := by
  rintro ⟨tw,a,up,yes⟩
  obtain ⟨⟨_,_,_,no⟩,_⟩ := newNames N h z nh hh step bz t a tw up yes
  exact no u ut

theorem gh_section_image_failure
    (tt : M.TransitiveSet T) (rt : Rd_closed_d T)
    (top : GhHoldTable Z T w W P m F cx Sx Hx)
    (newNames : GhHoldRivalNewNames Z w C Y q y U W P Sx m F b i j A)
    (nh : Kh_counted_d w N) (hh : Kh_counted_d w h)
    (step : GhEchoArrow Z true w y C Y q A N q h) (bz : Rd_entry_d b z h)
    (zp : M.mem z P) (iw : M.mem i w)
    (ut : Rd_entry_d u t h) (tw : M.mem t W) :
    ∃ a, M.mem a P ∧ Senv_update_d J z i t a ∧ ¬ Ssat_d J W Sx P F m j a ∧
      ∀ a', Senv_update_d J z i t a' → a' = a := by
  obtain ⟨wt,wt',sp,_⟩ := gh_hold_contents Z top
  have stable := gh_move_stable Z tt rt wt wt' sp
  obtain ⟨a,up,_⟩ := senv_update_exists_l J Z (stable z zp).1 iw tw
  exact ⟨a,(stable z zp).2 i iw t tw a up,up,
    fun yes => gh_section_image_excluded Z newNames nh hh step bz ut ⟨tw,a,up,yes⟩,
    fun _ other => senv_update_unique_l J Z.1 other up⟩

/-- Even an arbitrary probe set works here. Only its trace needs a
preimage, and only along the current arrow. The top rank contains
that trace by downward closure for subsets in the decoded level. -/
theorem gh_section_canonical_failure
    (tt : M.TransitiveSet T) (rt : Rd_closed_d T)
    (inside : ∀ a, Kh_counted_d w a → M.mem a T)
    (frame : GhCutFrame Z T w q x α W P)
    (top : GhHoldTable Z T w W P m F cx Sx Hx)
    (newNames : GhHoldRivalNewNames Z w C Y q y U W P Sx m F b i j A)
    (nh : Kh_counted_d w N) (hh : Kh_counted_d w h)
    (step : GhEchoArrow Z true w y C Y q A N q h) (bz : Rd_entry_d b z h)
    (zp : M.mem z P) (iw : M.mem i w)
    (bb : Rd_entry_d B₀ B h) (cell : GhFiniteProbeCell (M:=M) W Q B v)
    (hit : GhSectionTrue Z W P Sx m F z i j v) :
    v ≠ B ∧ GhFiniteProbeCell (M:=M) W Q B B ∧
    ∃ c, M.mem c P ∧ Senv_update_d J z i B c ∧ ¬ Ssat_d J W Sx P F m j c ∧
      ∀ c', Senv_update_d J z i B c' → c' = c := by
  obtain ⟨vw,cut⟩ := cell
  obtain ⟨_,_,wt,rank,_⟩ := gh_hold_domain Z frame
  have bn := (gh_echo_elem_inj Z step.2.2.2.2.2.1).1.output_mem_of_pairMember bb
  have bw := rank.subset_mem_l tt wt vw (inside B (gh_hc_trans N nh B bn))
    (fun a ab => ((cut a).mp ab).2)
  refine ⟨fun eq => gh_section_image_excluded Z newNames nh hh step bz bb (eq ▸ hit),
    ⟨bw,fun a => ⟨fun ab => ⟨((cut a).mp ab).1,ab⟩,And.right⟩⟩,?_⟩
  exact gh_section_image_failure Z tt rt top newNames nh hh step bz zp iw bb bw

/-- Even one successful named value at even one of these replies
contradicts the uniform departure conclusion. -/
theorem gh_section_no_single_reply
    (newNames : GhHoldRivalNewNames Z w C Y q y U W P Sx m F b i j A) :
    ¬ ∃ N h z Q₀ Q B₀ B v, Kh_counted_d w N ∧ Kh_counted_d w h ∧
      GhEchoArrow Z true w y C Y q A N q h ∧ Rd_entry_d b z h ∧ M.mem z P ∧
      Finite_d J w Q ∧ Rd_entry_d Q₀ Q h ∧ Rd_entry_d B₀ B h ∧
      GhFiniteProbeCell (M:=M) W Q B v ∧
      GhSectionTrue Z W P Sx m F z i j v ∧ GhSectionTrue Z W P Sx m F z i j B := by
  rintro ⟨N,h,z,_,_,_,_,_,nh,hh,step,bz,_,_,_,bb,_,_,yes⟩
  exact gh_section_image_excluded Z newNames nh hh step bz bb yes

#print axioms gh_section_image_excluded
#print axioms gh_section_image_failure
#print axioms gh_section_canonical_failure
#print axioms gh_section_no_single_reply
end UltimateL.Intro.RankMarker
