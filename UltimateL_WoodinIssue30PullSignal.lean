import UltimateL_WoodinIssue30TrueTwoStep
/-!
# Pulling the original signal down to a countable elementary piece

Only the smaller model needs to admit new external generic filters.
The ground-to-ground step is just elementarity of forcing with the
canonical star name and check parameters.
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

variable {N : Structure.{0}} (D : N.Models ZFC)
  {π : M.Domain → N.Domain} (elem : Elementary π)
local_alias "zN" => ZFC.models_zf_l D

include hw lim cof high elem in
set_option maxHeartbeats 1100000 in
theorem pull_signal
    (nc : Unbounded D (π Ω)) (no : N.IsOrdinal (π Ω))
    (count : ∃ e : Nat → M.Domain, Function.Surjective e)
    (start : Signal D (π w) (π Ω) (π Q) (π S) ψ l (a.map π)) :
    Signal C w Ω Q S ψ l a := by
  obtain ⟨H,gh,i,X,b,over,rx,tr⟩ := start
  obtain ⟨o,empty⟩ := KP.exists_empty k
  have top := empty_mem Z high hw empty
  obtain ⟨v,sur⟩ := count
  obtain ⟨G,gg,_⟩ := internal_generic_l (Levy.poset Z high) v sur top (fun eq => empty o (eq.symm ▸ top))
  obtain ⟨j,under⟩ := Classical.axiomOfChoice (gval_exists_l Z gg)
  obtain ⟨r,star⟩ := name_exists Z high hw empty lim.1
  obtain ⟨Y,qy,ry⟩ := StarName.value C high hw lim.1 (cofinal_of_woodins C cof) empty star gg
  have lev := (elem_levy C D elem K Q S).mp high
  have nw := issue30_elem_omega elem hw
  have ne := elem_empty elem empty
  have st := elem_star C D elem star
  have qx := StarName.read D lev nw no (cofinal_of_woodins D nc) ne st gh rx
  let η := (a.map j).row (j w) Y
  let θ := ((a.map π).map i).row (i (π w)) X
  let Hit (d : Fin 9) (t : M.Domain) :=
    (t = r ∨ ∃ c, Check_d M o c t) ∧
    (π t = π r ∨ ∃ c, Check_d N (π o) c (π t)) ∧
    Qval_d M Q S Q G t (η.bound d) ∧ Qval_d N (π Q) (π S) (π Q) H (π t) (θ.bound d)
  have add (d : Fin 9) (c : M.Domain) (left : η.bound d = j c) (right : θ.bound d = i (π c)) :
      ∃ t, Hit d t := by
    obtain ⟨t,ck,_⟩ := zf_check_l M Z top c
    have up := (em_check_l Z.1 zN.1 π elem).mp ck
    refine ⟨t,.inr ⟨c,ck⟩,.inr ⟨π c,up⟩,?_,?_⟩
    · rw [left]
      exact read_check C high hw empty gg (under c) ck
    · rw [right]
      exact read_check D lev nw ne gh (over (π c)) up
  have names (d : Fin 9) : ∃ t, Hit d t :=
    Fin.cases (add 0 w rfl rfl) (Fin.cases (add 1 a.tree rfl rfl)
    (Fin.cases (show ∃ t, Hit 2 t from ⟨r,.inl rfl,.inl rfl,qy,qx⟩)
    (Fin.cases (add 3 a.p rfl rfl) (Fin.cases (add 4 a.x rfl rfl)
    (Fin.cases (add 5 a.f rfl rfl) (Fin.cases (add 6 a.g rfl rfl)
    (Fin.cases (add 7 a.β rfl rfl) (Fin.cases (add 8 a.y rfl rfl)
    (fun z => z.elim0))))))))) d
  obtain ⟨f,all⟩ := Classical.axiomOfChoice names
  let ρ : Env M 9 := ⟨f,fun _ => o⟩
  have left := StarName.top_truth Z high hw lim.1 empty star gg (ask ψ l b)
    (ask_closed ψ l b) ρ (fun d => (all d).1) η (fun d => (all d).2.2.1)
  have right := StarName.top_truth zN lev nw no ne st gh (ask ψ l b)
    (ask_closed ψ l b) (image_env_l π ρ) (fun d => (all d).2.1) θ (fun d => (all d).2.2.2)
  exact ⟨G,gg,j,Y,b,under,ry,left.mp
    ((em_forces_l π elem _ (ask_closed ψ l b) ρ Q S Q o).mpr (right.mpr tr))⟩

#print axioms pull_signal
end SmallStep
end UltimateL.Intro.WeakCollapse.Steel66
