import UltimateL_WoodinIssue30RefuteMarked
/-!
# Pull down all fields of the original marked failure

Both elementary maps land in the same comparison structure. The
copy of the condition is prescribed independently by the ladder;
changing it after taking the hull is not allowed.
-/
namespace UltimateL.Intro.WeakCollapse.Steel66
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
open Steel67 FiniteShell Relative ProductLevy
variable {M : Structure.{0}} (C : M.Models ZFC) {w Λ V b X Y pack : M.Domain}
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
open Symmetric SmallStep
namespace TwinGround
variable (F : TwinGround M w Λ pack)
local_alias "zN" => ZFC.models_zf_l F.cn
local_alias "zW" => ZFC.models_zf_l F.cw
local_alias "zK" => ZFC.models_zf_l F.ck
local_alias "kN" => ZF.modelsKP zN
local_alias "kW" => ZF.modelsKP zW
local_alias "kK" => ZF.modelsKP zK

variable {δ Q T D ν A : M.Domain} {d q r y u Y c : F.W.Domain}
  (eqd : F.π d = F.μ δ)
include C eqd in
theorem pull_horizon (hw : M.IsOmega w) (lim : M.IsLimitOrdinal Λ)
    (wl : M.mem w Λ) (cof : Unbounded C Λ)
    (sd : StageWoodin k δ) (dl : M.mem δ Λ) :
    F.W.IsOmega F.n ∧ F.W.IsLimitOrdinal F.l ∧ Unbounded F.cw F.l ∧
      StageWoodin kW d ∧ F.W.mem d F.l := by
  let ρ : Env M 3 := ⟨fun i => [w,Λ,δ].get i,fun _ => w⟩
  let η : Env F.W 3 := ⟨fun i => [F.n,F.l,d].get i,fun _ => F.n⟩
  have eq : image_env_l F.π η = image_env_l F.μ ρ := by
    unfold image_env_l
    rw [Env.mk.injEq]
    exact ⟨funext (Fin.cases F.omega (Fin.cases F.height (Fin.cases eqd
      (fun i => i.elim0)))),funext fun _ => F.omega⟩
  have h : F.W.IsOmega F.n ∧ F.W.IsOrdinal F.l ∧ F.W.mem F.n F.l ∧
      F.W.mem d F.l ∧ Unbounded F.cw F.l := by
    apply (horizon_sat_l F.cw η).mp
    apply (F.ground _ horizon_m_freeClosed η).mpr
    rw [eq]
    exact (F.diag _ horizon_m_freeClosed ρ).mp
      ((horizon_sat_l C ρ).mpr ⟨hw,lim.1,wl,dl,cof⟩)
  have step : StageWoodin kW d := by
    apply (stageWoodin_sat_l kW η (.bound 2)).mp
    apply (F.ground _ (stageWoodin_m_freeClosed _ rfl) η).mpr
    rw [eq]
    exact (F.diag _ (stageWoodin_m_freeClosed _ rfl) ρ).mp
      ((stageWoodin_sat_l k ρ (.bound 2)).mpr sd)
  obtain ⟨nw,no,low,below,co⟩ := h
  refine ⟨nw,⟨no,⟨F.n,low⟩,?_⟩,co,step,below⟩
  intro x hx
  obtain ⟨t,ht,xt,_⟩ := co x hx
  exact ⟨t,ht,xt⟩

include C eqd in
theorem pull_fault (φ : UnarySchema 5) (a : Packet M) (a' : Packet F.W)
    (align : a'.map F.π = a.map F.μ) (eqc : F.π c = F.μ b)
    (eqa : F.π Y = F.μ A) (eqq : F.π q = F.μ Q) (eqt : F.π r = F.μ T)
    (eqy : F.π y = F.μ D) (equ : F.π u = F.μ ν)
    (ex : Issue30Exact φ (args5 a) w A) (rp : Issue30Rep C w δ A Q T D ν)
    (bad : MarkedFault φ (args5 a) Q T D ν b) :
    Issue30Exact φ (args5 a') F.n Y ∧ Issue30Rep F.cw F.n d Y q r y u ∧
    MarkedFault φ (args5 a') q r y u c := by
  have eq : image_env_l F.π (args5 a') = image_env_l F.μ (args5 a) := by
    rw [shuffle,shuffle,align]
  refine ⟨(image_exact F.cw F.cn F.ground).mpr ?_,
    (image_rep F.cw F.cn F.ground).mpr ?_,(image_fault F.cw F.cn F.ground).mpr ?_⟩
  · rw [eq,F.omega,eqa]
    exact (image_exact C F.cn F.diag).mp ex
  · rw [F.omega,eqd,eqa,eqq,eqt,eqy,equ]
    exact (image_rep C F.cn F.diag).mp rp
  · rw [eq,eqq,eqt,eqy,equ,eqc]
    exact (image_fault C F.cn F.diag).mp bad

end TwinGround
#print axioms TwinGround.pull_horizon
#print axioms TwinGround.pull_fault
end UltimateL.Intro.WeakCollapse.Steel66
