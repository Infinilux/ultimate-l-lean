import UltimateL_WoodinGHHoldRank

/-! Carry one actual assignment update along the elementary map. -/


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
theorem gh_hold_update
    (h0 : Rd_entry_d u u' f)
    (h1 : Rd_entry_d i i f)
    (h2 : Rd_entry_d v v' f)
    (h3 : Rd_entry_d b b' f) :
    Senv_update_d J u i v b ↔ Senv_update_d J u' i v' b' := by
  have fn := (gh_echo_elem_inj Z (show GhEchoElem Z w C T f from map.2.2.2.2)).1
  have d0 := fn.input_mem_of_pairMember h0
  have e0 := fn.output_mem_of_pairMember h0
  have d1 := fn.input_mem_of_pairMember h1
  have e1 := fn.output_mem_of_pairMember h1
  have d2 := fn.input_mem_of_pairMember h2
  have e2 := fn.output_mem_of_pairMember h2
  have d3 := fn.input_mem_of_pairMember h3
  have e3 := fn.output_mem_of_pairMember h3
  let p : Nonempty {i // M.mem i C} := ⟨⟨u,d0⟩⟩
  let t' : Nonempty {i // M.mem i T} := ⟨⟨u',e0⟩⟩
  let η : Env (rt_model_l C p) 4 :=
    ⟨fun r => [⟨u,d0⟩,⟨i,d1⟩,⟨v,d2⟩,⟨b,d3⟩].get r,fun _ => ⟨u,d0⟩⟩
  let ρ : Env (rt_model_l T t') 4 :=
    ⟨fun r => [⟨u',e0⟩,⟨i,e1⟩,⟨v',e2⟩,⟨b',e3⟩].get r,fun _ => ⟨u',e0⟩⟩
  let ψ : Formula 1 4 := senv_update_m (𝒞:=kpair_convention_l) .newest (.bound 1) (.bound 2) (.bound 3)
  have cl : ψ.FreeClosed := senv_update_m_freeClosed _ _ _ _ rfl rfl rfl rfl
  have law := gh_hull_agree Z hw map p t' ψ cl η ρ (Fin.cases h0 (Fin.cases h1 (Fin.cases h2 (Fin.cases h3 (fun i => i.elim0)))))
  have left := (senv_update_sat_l (rt_pair_l map.1 p Z.1 (gh_rud_pair Z rc))
    (rt_model_ext_l Z.1 map.1 p) η .newest (.bound 1) (.bound 2) (.bound 3)).trans
      (gh_rud_update Z map.1 p rc ⟨u,d0⟩ ⟨i,d1⟩ ⟨v,d2⟩ ⟨b,d3⟩)
  have right := (senv_update_sat_l (rt_pair_l tt t' Z.1 (gh_rud_pair Z rt))
    (rt_model_ext_l Z.1 tt t') ρ .newest (.bound 1) (.bound 2) (.bound 3)).trans
      (gh_rud_update Z tt t' rt ⟨u',e0⟩ ⟨i,e1⟩ ⟨v',e2⟩ ⟨b',e3⟩)
  exact left.symm.trans (law.trans right)

#print axioms gh_hold_update
end UltimateL.Intro.RankMarker
