import UltimateL_WoodinGHMoveRud
import UltimateL_WoodinGHCutFrame

/-! Extract the ambient numerical code and ordinal-parameter sequence
from a complete frame. These data are independent of the carrier. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative

variable {S κ B C T F X Y a b w : M.Domain}
local_alias "P₀" => ZF.models_kpi_l Z

open Pmax
variable {D E H R U V L G P Q Y' o p q t f g h i j k l s u v x y z F' μ : M.Domain}

variable {A Z' c d n m N W r α θ : M.Domain} (hw : M.IsOmega w) (dc : Dc_d J w)
variable {δ β γ Ω Z₀ d' l' u' v' : M.Domain}

variable {e c' m' x' α' β' X' E' a' s' t' p' z' : M.Domain}

def GhMoveTrace (B w q x α X E : M.Domain) : Prop :=
  ∃ z p t e a s, M.mem w B ∧ M.mem x B ∧ M.mem X B ∧ M.mem s B ∧
    Oc_pair_d J α z t ∧ Oc_pair_d J t p q ∧ Sc_num_d J w a z ∧ Oc_seq_d J w s p ∧
    (∀ i, ¬ M.mem i e) ∧ M.mem e X ∧ GhRelativeAssignments Z B w X E ∧
    GhFixedLocal Z B w X e a s x E ∧
    ∀ y, M.mem y B → GhFixedLocal Z B w X e a s y E → y = x

set_option maxHeartbeats 1400000 in
theorem gh_move_trace (tb : M.TransitiveSet B) (rb : Rd_closed_d B)
    (frame : GhCutFrame Z B w q x α X E) : GhMoveTrace Z B w q x α X E := by
  obtain ⟨z,p,t,e,a,s,wb,bx,xb,_,ab,sb,h,k,_,zero,ex,sc,os,space,loc,only⟩ := frame
  let n : Nonempty {y // M.mem y B} := ⟨⟨w,wb⟩⟩
  let u : (rt_model_l B n).Domain := ⟨w,wb⟩
  have code := gh_rud_sc_num_up Z tb n rb u ⟨a,ab⟩ ⟨z,h.2.1⟩
    ((gh_syntax_tape_read Z tb n rb _ _ _).mpr sc)
  have seq := gh_rud_oc_seq_up Z tb n rb u ⟨s,sb⟩ ⟨p,k.2.1⟩
    ((gh_seq_tape_read Z tb n rb _ _ _).mpr os)
  exact ⟨z,p,t,e,a,s,wb,bx,xb,sb,gh_pair_cert_ambient Z h,gh_pair_cert_ambient Z k,
    code,seq,zero,ex,space,loc,only⟩

theorem gh_move_height (frame : GhCutFrame Z B w q x α X D)
    (frame' : GhCutFrame Z C w q y β Y E) : α = β := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,h,k,_⟩ := frame
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,h',k',_⟩ := frame'
  obtain ⟨rfl,_⟩ := oc_pair_injective_l J Z (gh_pair_cert_ambient Z k) (gh_pair_cert_ambient Z k')
  exact (oc_pair_injective_l J Z (gh_pair_cert_ambient Z h) (gh_pair_cert_ambient Z h')).1

#print axioms gh_move_trace
#print axioms gh_move_height
end UltimateL.Intro.RankMarker
