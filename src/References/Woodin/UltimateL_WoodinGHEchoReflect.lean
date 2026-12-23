import UltimateL_WoodinGHEchoComplete

/-! Compression of a counterexample to a countable transitive domain.
All four parameters must be fixed by the collapse. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax

variable {T : M.Domain} (tr : M.TransitiveSet T)
  (nt : Nonempty {x // M.mem x T}) (rud : Rd_closed_d T)
local_alias "N" => rt_model_l T nt
local_alias "P₀" => gh_rud_pair Z rud
local_alias "I" => rt_pair_l tr nt Z.1 P₀

include tr rud in
theorem gh_echo_read (ρ : Env N 4) :
    Formula.satisfies ρ ghEchoFault ↔
      GhEchoFault Z T (ρ.bound 0).val (ρ.bound 1).val (ρ.bound 2).val (ρ.bound 3).val :=
  (ghEchoFault_sat_l I (rt_model_ext_l Z.1 tr nt) ρ .newest (.bound 1) (.bound 2) (.bound 3)).trans
    (gh_echo_fault_read Z tr nt rud _ _ _ _)

variable {w X Y j H : M.Domain} (hw : M.IsOmega w) (dc : Dc_d J w)
    (hc : ∀ z, M.mem z H ↔ Kh_counted_d w z)

include hw dc hc in
set_option maxHeartbeats 2400000 in
theorem gh_echo_reflect (xh : Kh_counted_d w X) (yh : Kh_counted_d w Y)
    (jh : Kh_counted_d w j) {U : M.Domain} (fault : GhEchoFault Z U w X Y j) :
    GhEchoFault Z H w X Y j := by
  obtain ⟨D,dh,m⟩ := gh_hc_family Z hw (fun i : Fin 4 => [w,X,Y,j].get i)
    (Fin.cases (gh_counted_omega_reals Z hw).1 (Fin.cases xh (Fin.cases yh
      (Fin.cases jh (fun i => i.elim0)))))
  obtain ⟨A,ta,sa,da,_⟩ := gh_hull_support Z hw dh dh
  obtain ⟨V,tv,rv,both⟩ := gh_echo_cover Z (fun i : Fin 2 => [A,U].get i)
  have sub := tv A (both 0)
  obtain ⟨B,l,emb⟩ := gh_hull_collapse Z hw dc tv ta ⟨D,da⟩ sub sa
  have rb := gh_hc_hull_rud Z hw tv rv emb da (sub D da)
  let nb : Nonempty {x // M.mem x B} := ⟨⟨D,emb.2.2.1 D da⟩⟩
  let nv : Nonempty {x // M.mem x V} := ⟨⟨D,sub D da⟩⟩
  let v : Fin 4 → M.Domain := fun i => [w,X,Y,j].get i
  have va (i) : M.mem (v i) A := ta D da _ (m i)
  let η : Env (rt_model_l B nb) 4 :=
    ⟨fun i => ⟨v i,emb.2.2.1 _ (va i)⟩,fun _ => ⟨D,emb.2.2.1 D da⟩⟩
  let ρ : Env (rt_model_l V nv) 4 :=
    ⟨fun i => ⟨v i,sub _ (va i)⟩,fun _ => ⟨D,sub D da⟩⟩
  have same := gh_hull_agree Z hw emb nb nv ghEchoFault gh_echo_closed η ρ
    (fun i => emb.2.2.2.1 _ (va i))
  have low := (gh_echo_read Z emb.1 nb rb η).mp (same.mpr
    ((gh_echo_read Z tv nv rv ρ).mpr (gh_echo_fault_up Z (tv U (both 1)) fault)))
  exact gh_echo_fault_up Z (fun a ab => (hc a).mpr
    (gh_counted_subset Z hw emb.1 emb.2.1 (emb.1 a ab))) low

#print axioms gh_echo_read
#print axioms gh_echo_reflect
end UltimateL.Intro.RankMarker
