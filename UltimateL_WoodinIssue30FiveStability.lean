import UltimateL_WoodinIssue30InternalStable
import UltimateL_WoodinIssue30TraceOfFive
/-!
# Two-step stability of the actual five-parameter read

Begin at the given H and its very same success, without a ground β
or a separate correctness assumption for either intermediate model.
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
open Symmetric Window
variable {X₀ B S : M.Domain} {H : M.Domain → Prop}
local_alias "T" => extension_l M Z B S B H
variable (hw : M.IsOmega w) (lim : M.IsLimitOrdinal Λ) (wl : M.mem w Λ)
  (cof : Unbounded C Λ) (ψ : Rt_form_m 4)
  (L : Levy Z w Λ X₀ B S) (orig : Generic_d M B S B H)
  (j : FullMap M T) (ground : ∀ z, Gval_d M B S B H z (j.map z))
  (s p x f g : M.Domain)
  {D : Structure.{0}} (zd : D.Models ZF) (d : FullMap D T) (m : Env D 10)
  (old : Formula.satisfies m (fromLeft_m ψ))
  (origR : ReadsStar C w Λ B S H (d.map (m.bound 3)))
  (tree : d.map (m.bound 2) = j.map s)
  (cond : d.map (m.bound 4) = j.map p) (px : d.map (m.bound 5) = j.map x)
  (pf : d.map (m.bound 6) = j.map f) (pg : d.map (m.bound 7) = j.map g)
local_alias "τ" => issue30FiniteSchema ψ
local_alias "σ" => issue30PointedSchema τ
local_alias "addr" => issue30AddressSchema τ
local_alias "target" => issue30PositionSchema issue30VirtualSchema addr

local_alias "χ" => issue30VirtualReadSchema ψ
local_alias "row₅" => issue30Args p s x f g


include hw L orig ground zd old origR tree cond px pf pg in
theorem ground_signal (l : List Request) :
    ∃ β, M.IsOrdinal β ∧ d.map (m.bound 8) = j.map β ∧
      SmallStep.Signal C w Λ B S ψ l (⟨s,p,x,f,g,β,x⟩ : Packet M) := by
  classical
  obtain ⟨omega,β,ob,pos⟩ := ground_position C hw ψ L orig j ground zd d m old
  let a : Packet M := ⟨s,p,x,f,g,β,x⟩
  let b := decide (T.mem (j.map x) (d.map (m.bound 9)))
  have bit : T.mem (j.map x) (d.map (m.bound 9)) ↔ b = true := decide_eq_true_iff.symm
  refine ⟨β,ob,pos,H,orig,j.map,_,b,ground,origR,?_⟩
  apply ask_of_original zd ψ l b ((a.map j.map).row (j.map w) (d.map (m.bound 3))) d m old _ bit
  exact Fin.cases omega (Fin.cases tree (Fin.cases rfl (Fin.cases cond (Fin.cases px
    (Fin.cases pf (Fin.cases pg (Fin.cases pos (fun i => i.elim0))))))))

include hw lim wl cof L orig ground zd old origR tree cond px pf pg in
set_option maxHeartbeats 1300000 in
theorem stability_of_five :
    ∀ δ, M.mem δ Λ →
      Formula.satisfies (((row₅).push w).push δ) (issue30Stable_m χ) := by
  obtain ⟨l,works⟩ := finite_comparison ψ
  obtain ⟨β,_,_,sig⟩ := ground_signal C hw ψ L orig j ground s p x f g zd d m old origR tree cond px pf pg l
  intro δ dl
  exact SmallStep.stable C hw lim wl cof L ψ l ⟨s,p,x,f,g,β,x⟩ works sig dl

#print axioms ground_signal
#print axioms stability_of_five
end UltimateL.Intro.WeakCollapse.Steel66
