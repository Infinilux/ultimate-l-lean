import UltimateL_WoodinGHMovingCompetition
import UltimateL_WoodinGHTruthEcho

/-! Read the ordinal decomposition, program, parameter list and relative
rank together inside the actual carriers. No fixed height is needed. -/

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
variable (φ : Formula 1 2) (cl : φ.FreeClosed)

variable {α β U V W e o l B' C' D' E' F' G' H' R' S' V' b' c' d' g' k' s' u' v' x' y' z' : M.Domain}

section
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_option maxHeartbeats 2800000 in
set_predicate GhMovingKey_d / ghMovingKey_m (w q α V a s) in M using I :=
  ⟪∃ z p t, oc_pair_sat_l(α,z,t) ∧ oc_pair_sat_l(t,p,q) ∧
    v_sat_l(α,V) ∧ Sc_num_d(w,a,z) ∧ oc_seq_sat_l(w,s,p)⟫
end

def GhMovingKey (C w q α V a s : M.Domain) : Prop :=
  ∃ z p t, GhPairCert J C α z t ∧ GhPairCert J C t p q ∧ Vr_d C α V ∧
    GhSyntaxTape Z C w a z ∧ GhSeqTape Z C w s p

section
variable (tr : M.TransitiveSet T) (nt : Nonempty {z // M.mem z T}) (rud : Rd_closed_d T)
local_alias "N" => rt_model_l T nt
local_alias "P₀" => rt_pair_l tr nt Z.1 (gh_rud_pair Z rud)

set_option maxHeartbeats 2200000 in
theorem gh_moving_key_read (u Q i X A b : (N).Domain) :
    GhMovingKey_d P₀ u Q i X A b ↔ GhMovingKey Z T u.val Q.val i.val X.val A.val b.val := by
  have pair := gh_pair_cert_read Z tr nt rud
  constructor
  · rintro ⟨z,p,t,pt,pq,rank,num,seq⟩
    exact ⟨z.val,p.val,t.val,(pair i z t).mp pt,(pair t p Q).mp pq,
      gh_native_v_to_rank Z tr nt rud i X rank,
      (gh_syntax_tape_read Z tr nt rud u A z).mp num,(gh_seq_tape_read Z tr nt rud u b p).mp seq⟩
  rintro ⟨z,p,t,pt,pq,rank,num,seq⟩
  let z' : (N).Domain := ⟨z,pt.2.1⟩
  let p' : (N).Domain := ⟨p,pq.2.1⟩
  let t' : (N).Domain := ⟨t,pq.1⟩
  exact ⟨z',p',t',(pair i z' t').mpr pt,(pair t' p' Q).mpr pq,
    gh_rank_to_native_v Z tr nt rud i X rank,
    (gh_syntax_tape_read Z tr nt rud u A z').mpr num,(gh_seq_tape_read Z tr nt rud u b p').mpr seq⟩
end

variable (map : GhHullMap Z w T B C f) (rc : Rd_closed_d C)
  (tt : M.TransitiveSet T) (rt : Rd_closed_d T)

include hw map rc tt rt in
set_option maxHeartbeats 4200000 in
theorem gh_moving_key_image (ww : Rd_entry_d w w f) (qr : Rd_entry_d q r f)
    (ab : Rd_entry_d α β f) (vw : Rd_entry_d V W f) (aa : Rd_entry_d a a f)
    (ss : Rd_entry_d s s' f) :
    GhMovingKey Z C w q α V a s ↔ GhMovingKey Z T w r β W a s' := by
  have fn := (gh_echo_elem_inj Z (show GhEchoElem Z w C T f from map.2.2.2.2)).1
  have dom {i o : M.Domain} (io : Rd_entry_d i o f) := fn.input_mem_of_pairMember io
  have ran {i o : M.Domain} (io : Rd_entry_d i o f) := fn.output_mem_of_pairMember io
  let n : Nonempty {i // M.mem i C} := ⟨⟨w,dom ww⟩⟩
  let h : Nonempty {i // M.mem i T} := ⟨⟨w,ran ww⟩⟩
  let η : Env (rt_model_l C n) 6 :=
    ⟨fun i => [⟨w,dom ww⟩,⟨q,dom qr⟩,⟨α,dom ab⟩,⟨V,dom vw⟩,⟨a,dom aa⟩,⟨s,dom ss⟩].get i,
      fun _ => ⟨w,dom ww⟩⟩
  let ρ : Env (rt_model_l T h) 6 :=
    ⟨fun i => [⟨w,ran ww⟩,⟨r,ran qr⟩,⟨β,ran ab⟩,⟨W,ran vw⟩,⟨a,ran aa⟩,⟨s',ran ss⟩].get i,
      fun _ => ⟨w,ran ww⟩⟩
  let ψ : Formula 1 6 := ghMovingKey_m (𝒞:=kpair_convention_l) .newest (.bound 1)
    (.bound 2) (.bound 3) (.bound 4) (.bound 5)
  have closed : ψ.FreeClosed := ghMovingKey_m_freeClosed _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl
  have law := gh_hull_agree Z hw map n h ψ closed η ρ (Fin.cases ww (Fin.cases qr
    (Fin.cases ab (Fin.cases vw (Fin.cases aa (Fin.cases ss (fun i => i.elim0)))))))
  have left := (ghMovingKey_sat_l (rt_pair_l map.1 n Z.1 (gh_rud_pair Z rc))
    (rt_model_ext_l Z.1 map.1 n) η .newest (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)).trans
      (gh_moving_key_read Z map.1 n rc _ _ _ _ _ _)
  have right := (ghMovingKey_sat_l (rt_pair_l tt h Z.1 (gh_rud_pair Z rt))
    (rt_model_ext_l Z.1 tt h) ρ .newest (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)).trans
      (gh_moving_key_read Z tt h rt _ _ _ _ _ _)
  exact left.symm.trans (law.trans right)

#print axioms gh_moving_key_read
#print axioms gh_moving_key_image
end UltimateL.Intro.RankMarker
