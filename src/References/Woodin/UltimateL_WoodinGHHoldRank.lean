import UltimateL_WoodinGHEchoCofinal
import UltimateL_WoodinGHExitAtState

/-! An elementary map sends a relative rank to the corresponding rank
in the target even when the two levels have different members. -/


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
set_option maxHeartbeats 3200000 in
theorem gh_hold_rank_read
    (h0 : Rd_entry_d α α f)
    (h1 : Rd_entry_d V W f) :
    Vr_d C α V ↔ Vr_d T α W := by
  have fn := (gh_echo_elem_inj Z (show GhEchoElem Z w C T f from map.2.2.2.2)).1
  have d0 := fn.input_mem_of_pairMember h0
  have e0 := fn.output_mem_of_pairMember h0
  have d1 := fn.input_mem_of_pairMember h1
  have e1 := fn.output_mem_of_pairMember h1
  let p : Nonempty {i // M.mem i C} := ⟨⟨α,d0⟩⟩
  let t' : Nonempty {i // M.mem i T} := ⟨⟨α,e0⟩⟩
  let η : Env (rt_model_l C p) 2 :=
    ⟨fun i => [⟨α,d0⟩,⟨V,d1⟩].get i,fun _ => ⟨α,d0⟩⟩
  let ρ : Env (rt_model_l T t') 2 :=
    ⟨fun i => [⟨α,e0⟩,⟨W,e1⟩].get i,fun _ => ⟨α,e0⟩⟩
  let ψ : Formula 1 2 := v_m kpair_convention_l .newest (.bound 1)
  have cl : ψ.FreeClosed := v_m_freeClosed _ _ _ rfl rfl
  have law := gh_hull_agree Z hw map p t' ψ cl η ρ (Fin.cases h0 (Fin.cases h1 (fun i => i.elim0)))
  have left := gh_native_v_sat Z map.1 p rc η .newest (.bound 1)
  have right := gh_native_v_sat Z tt t' rt ρ .newest (.bound 1)
  exact left.symm.trans (law.trans right)

include hw map rc tt rt in
theorem gh_hold_rank (ab : M.mem α B)
    (vc : M.mem V C) (wt : M.mem W T) (left : Vr_d C α V) (right : Vr_d T α W) :
    Rd_entry_d V W f := by
  have fn := (gh_echo_elem_inj Z (show GhEchoElem Z w C T f from map.2.2.2.2)).1
  obtain ⟨v,vt,vv⟩ := fn.2.2 V vc
  have h := (gh_hold_rank_read Z hw map rc tt rt (map.2.2.2.1 α ab) vv).mp left
  obtain rfl := Vr_d.unique_l Z tt vt wt h right
  exact vv

#print axioms gh_hold_rank_read
#print axioms gh_hold_rank
end UltimateL.Intro.RankMarker
