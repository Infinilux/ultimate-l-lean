import UltimateL_WoodinIssue30PullSignal
/-!
# The internal stability sentence over arbitrary ZFC structures

Take an actual elementary submodel containing the thirteen grounds;
pull only the finite signed question, not the existence of an
external filter. Push the first-order stability sentence back.
-/
namespace UltimateL.Intro.WeakCollapse.Steel66
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
open Steel67 FiniteShell Relative ProductLevy
namespace SmallStep
open OrdinaryTailProof
variable {M : Structure.{0}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
open Symmetric
variable {w κ α Ω A P R K Q S B V X T b : M.Domain}
  {g : M.Domain → Prop}
local_alias "L" => extension_l M Z X T X g
variable {μ δ : M.Domain}
open Window
variable (hw : M.IsOmega w) (lim : M.IsLimitOrdinal Ω) (wl : M.mem w Ω)
  (cof : Unbounded C Ω) (high : Levy Z w Ω K Q S)
  (ψ : Rt_form_m 4) (l : List Request) (a : Packet M)
  (works : ∀ A : Diagram, Admits A l → Input ψ A → FiniteShell.Output ψ A)
  (start : Signal C w Ω Q S ψ l a)

open FirstOrderSemantics

set_predicate Horizon / horizon_m (t:3) bound in M using I,k,Z.1 :=
  ⟪Formula.satisfies_isOmega_iff(t[0] ) ∧ KP.ord0_sat_l(t[1] ) ∧
    t[0] ∈ t[1] ∧ t[2] ∈ t[1] ∧
    ∀ d ∈ t[1] , ∃ κ ∈ t[1] , d ∈ κ ∧ woodin_sat_l(κ)⟫

include hw lim wl cof high works start in
set_option maxHeartbeats 1600000 in
theorem stable (dΩ : M.mem δ Ω) :
    Formula.satisfies (((args5 a).push w).push δ) (issue30Stable_m (issue30VirtualReadSchema ψ)) := by
  let v : Fin 13 → M.Domain := fun i =>
    [w,Ω,δ,K,Q,S,a.tree,a.p,a.x,a.f,a.g,a.β,a.y].get i
  obtain ⟨A,elA,inc,ext,enum,onto⟩ := countable_parameters_l M Z.1 v
  let N := reduct A.structure_m
  have D : N.Models ZFC := (submodel_models_l A elA C.1 ZFC).mpr C
  let π : N.Domain → M.Domain := Subtype.val
  have elem : Elementary π := fun φ hc ρ => submodel_formula_l A elA Z.1 ext φ hc ρ
  let t : Fin 13 → N.Domain := fun i => ⟨v i,inc i⟩
  let ρ : Env N 3 := ⟨fun i => [t 0,t 1,t 2].get i,fun _ => t 0⟩
  have small : N.IsOmega (t 0) ∧ N.IsOrdinal (t 1) ∧ N.mem (t 0) (t 1) ∧
      N.mem (t 2) (t 1) ∧ Unbounded D (t 1) :=
    (horizon_sat_l D ρ).mp ((elem _ horizon_m_freeClosed ρ).mpr
      ((horizon_sat_l C (image_env_l π ρ)).mpr ⟨hw,lim.1,wl,dΩ,cof⟩))
  obtain ⟨nw,no,wl',d',cof'⟩ := small
  have nl : N.IsLimitOrdinal (t 1) := by
    refine ⟨no,⟨t 0,wl'⟩,?_⟩
    intro d hd
    obtain ⟨s,sl,ds,_⟩ := cof' d hd
    exact ⟨s,sl,ds⟩
  have low := (elem_levy D C (w:=t 0) (Λ:=t 1) elem (t 3) (t 4) (t 5)).mpr high
  let p : Packet N := ⟨t 6,t 7,t 8,t 9,t 10,t 11,t 12⟩
  have sig := pull_signal D nw nl cof' low ψ l p C elem cof lim.1 ⟨enum,onto⟩ start
  have good := stable_countable D nw nl wl' cof' low ψ l p works sig ⟨enum,onto⟩ d'
  have up := (elem _ (issue30Stable_closed (issue30VirtualReadSchema ψ)) _).mp good
  rw [image_env_push_l,image_env_push_l,shuffle] at up
  exact up

#print axioms stable
end SmallStep
end UltimateL.Intro.WeakCollapse.Steel66
