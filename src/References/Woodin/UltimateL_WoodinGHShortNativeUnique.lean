import UltimateL_WoodinGHShortNativeLocal

/-! Coding and relative-rank uniqueness continue to hold for the shorter
assignment clause, including in a carrier that does not model KP. -/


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
local_alias "P" => gh_rud_pair Z rud
local_alias "I" => rt_pair_l tr nt Z.1 P


set_option maxHeartbeats 2400000 in
theorem gh_short_code_unique (w α z p x y : (N).Domain) (ow : M.IsOmega w.val)
    (hx : GhShortCode_d I α z p x) (hy : GhShortCode_d I α z p y) : x = y := by
  obtain ⟨v,X,e,a,s,ov,rx,ee,_,sa,cs,lx⟩ := hx
  obtain ⟨u,Y,d,b,r,ou,ry,ed,_,sb,cr,ly⟩ := hy
  have ext := rt_model_ext_l Z.1 tr nt
  have omega := rt_omega_l tr nt Z.1 w ow
  have ev := ov.eq_l ext omega
  have eu := ou.eq_l ext omega
  subst v
  subst u
  have hx := gh_native_v_to_rank Z tr nt rud α X rx
  have hy := gh_native_v_to_rank Z tr nt rud α Y ry
  have same : X = Y := Subtype.ext (hx.unique_l Z tr X.property Y.property hy)
  subst Y
  have eqe := ext.eq_of_same_members e d (fun i => iff_of_false (ee i) (ed i))
  subst d
  have eqa : a = b := Subtype.ext (sc_num_injective_l J Z ow
    (gh_rud_sc_num_up Z tr nt rud w a z sa) (gh_rud_sc_num_up Z tr nt rud w b z sb))
  subst b
  have eqs : s = r := Subtype.ext (oc_seq_injective_l J Z ow
    (gh_rud_oc_seq_up Z tr nt rud w s p cs) (gh_rud_oc_seq_up Z tr nt rud w r p cr))
  subst r
  exact ly.2 x lx.1

theorem gh_short_eval_unique (w q x y : (N).Domain) (ow : M.IsOmega w.val)
    (hx : GhShortEval_d I q x) (hy : GhShortEval_d I q y) : x = y := by
  obtain ⟨α,z,p,t,pa,pq,hx⟩ := hx
  obtain ⟨β,b,r,s,pb,pr,hy⟩ := hy
  have pair := gh_rud_oc_pair_up Z tr nt rud
  obtain ⟨et,ep⟩ := oc_pair_injective_l J Z (pair t p q pq) (pair s r q pr)
  have eqt : t = s := Subtype.ext et
  have eqp : p = r := Subtype.ext ep
  subst s
  subst r
  obtain ⟨ea,ez⟩ := oc_pair_injective_l J Z (pair α z t pa) (pair β b t pb)
  have eqa : α = β := Subtype.ext ea
  have eqz : z = b := Subtype.ext ez
  subst β
  subst b
  exact gh_short_code_unique Z tr nt rud w α z p x y ow hx hy

theorem gh_short_eval_ord (q x : (N).Domain) (h : GhShortEval_d I q x) :
    Formula.satisfies (⟨fun _ => q,fun _ => q⟩ : Env (N) 1) (KP.ord0_m .newest) := by
  obtain ⟨_,_,p,t,_,pq,_⟩ := h
  have oq := (oc_pair_types_l J Z (gh_rud_oc_pair_up Z tr nt rud t p q pq)).2.2
  let ρ : Env (N) 1 := ⟨fun _ => q,fun _ => q⟩
  let η : Env M 1 := image_env_l (M := rt_model_l T nt) (fun z => z.val) ρ
  exact (rt_model_delta_l tr nt (KP.ord0_delta_l .newest) ρ).mpr
    ((KP.ord0_sat_l K η .newest).mpr oq)

set_option maxHeartbeats 1800000 in
theorem gh_short_decode_read (q x : (N).Domain) :
    Formula.satisfies (⟨Fin.cases x (fun _ => q),fun _ => q⟩ : Env (N) 2) ghShortDecode ↔
      GhShortEval_d I q x :=
  by rw [ghShortDecode,ghShortEval_sat_l I (rt_model_ext_l Z.1 tr nt)]; rfl

#print axioms gh_short_code_unique
#print axioms gh_short_eval_unique
#print axioms gh_short_eval_ord
#print axioms gh_short_decode_read
end UltimateL.Intro.RankMarker
