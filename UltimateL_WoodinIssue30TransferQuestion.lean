import UltimateL_WoodinIssue30CommonStar
/-!
# Fixed truth from the specified original extension to the matched shell

The two grounds are compared only through the elementary span.
Their generics are not assumed equal or even external objects of
the same type. The common statements have ground checks and R*.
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
open Symmetric
namespace TwinGround
variable {C} (F : TwinGround M w Λ pack)
local_alias "zN" => ZFC.models_zf_l F.cn
local_alias "zW" => ZFC.models_zf_l F.cw
local_alias "zK" => ZFC.models_zf_l F.ck
local_alias "kN" => ZF.modelsKP zN
local_alias "kW" => ZF.modelsKP zW
local_alias "kK" => ZF.modelsKP zK
local_alias "G" => F.genericFilter
variable {A P R : F.W.Domain}
local_alias "E" => extension_l F.W zW P R P G
variable {X₀ B S : M.Domain} {H : M.Domain → Prop}
local_alias "T" => extension_l M Z B S B H

def Corresponds (C : M.Models ZFC) (x : T.Domain) (y : E.Domain) :=
  (ReadsStar C w Λ B S H x ∧ ReadsStar F.cw F.n F.l P R G y) ∨
  ∃ a b, F.π b = F.μ a ∧ Gval_d M B S B H a x ∧ Gval_d F.W P R P G b y

set_option maxHeartbeats 1800000 in
theorem transfer (C : M.Models ZFC) (hw : M.IsOmega w) (od : M.IsOrdinal Λ)
    (cof : CofinalCardinals C Λ)
    (L : Levy Z w Λ X₀ B S) (orig : Generic_d M B S B H)
    (po : F.π P = F.μ B) (ro : F.π R = F.μ S)
    (low : Levy zW F.n F.l A P R)
    {n} (φ : Formula 1 n) (closed : φ.FreeClosed) (η : Env T n) (θ : Env E n)
    (params : ∀ i, F.Corresponds C (P:=P) (R:=R) (η.bound i) (θ.bound i)) :
    Formula.satisfies η φ ↔ Formula.satisfies θ φ := by
  obtain ⟨nw,ol,cl⟩ := F.facts C hw od cof
  have gen := (F.change_order low).2
  obtain ⟨o,empty⟩ := KP.exists_empty k
  obtain ⟨u,none⟩ := KP.exists_empty kW
  have eo := zN.1.eq_of_same_members (F.π u) (F.μ o) (fun x =>
    iff_of_false (elem_empty F.ground none x) (elem_empty F.diag empty x))
  obtain ⟨r,star⟩ := name_exists Z L hw empty od
  obtain ⟨t,st⟩ := name_exists zW low nw none ol
  have rt := common_star C F.cw F.cn F.diag F.ground F.omega F.height po eo star st
  have names (i : Fin n) :
      ∃ pair : M.Domain × F.W.Domain, F.π pair.2 = F.μ pair.1 ∧
        (pair.1 = r ∨ ∃ a, Check_d M o a pair.1) ∧
        (pair.2 = t ∨ ∃ b, Check_d F.W u b pair.2) ∧
        Qval_d M B S B H pair.1 (η.bound i) ∧
        Qval_d F.W P R P G pair.2 (θ.bound i) := by
    rcases params i with ⟨one,two⟩|⟨a,b,ab,ax,by'⟩
    · exact ⟨(r,t),rt,.inl rfl,.inl rfl,StarName.read C L hw od cof empty star orig one,
        StarName.read F.cw low nw ol cl none st gen two⟩
    · obtain ⟨d,md,_⟩ := zf_check_l M Z (empty_mem Z L hw empty) a
      obtain ⟨f,wf,_⟩ := zf_check_l F.W zW (empty_mem zW low nw none) b
      exact ⟨(d,f),common_check C F.cw F.cn F.diag F.ground eo ab md wf,
        .inr ⟨a,md⟩,.inr ⟨b,wf⟩,read_check C L hw empty orig ax md,
        read_check F.cw low nw none gen by' wf⟩
  obtain ⟨a,all⟩ := Classical.axiomOfChoice names
  let ρ : Env M n := ⟨fun i => (a i).1,fun _ => o⟩
  let τ : Env F.W n := ⟨fun i => (a i).2,fun _ => u⟩
  have eq : image_env_l F.π τ = image_env_l F.μ ρ := by
    unfold image_env_l
    rw [Env.mk.injEq]
    exact ⟨funext fun i => (all i).1,funext fun _ => eo⟩
  have left := StarName.top_truth Z L hw od empty star orig φ closed ρ
    (fun i => (all i).2.1) η (fun i => (all i).2.2.2.1)
  have right := StarName.top_truth zW low nw ol none st gen φ closed τ
    (fun i => (all i).2.2.1) θ (fun i => (all i).2.2.2.2)
  apply left.symm.trans
  apply Iff.trans _ right
  rw [em_forces_l F.μ F.diag φ closed,em_forces_l F.π F.ground φ closed,eq,po,ro,eo]

#print axioms transfer
end TwinGround
end UltimateL.Intro.WeakCollapse.Steel66
