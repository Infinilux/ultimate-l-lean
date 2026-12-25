import UltimateL_WoodinIssue30TwinRead
/-!
# Transfer of a signed query in its entirety

Unpacking fixes the successful set simultaneously with the queried
membership or non-membership. The row does not name that set.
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
open Window
variable (ψ : Rt_form_m 4) (q : Packet F.W)

set_option maxHeartbeats 1300000 in
theorem compare_signed {O : Structure.{0}} (zo : O.Models ZF)
    (nw : F.W.IsOmega F.n) (real : Fn0_d (M:=F.W) F.n F.n q.y)
    (d : FullMap O F.N) (i : F.W.Domain → O.Domain) (U : O.Domain)
    (base : ∀ a, d.map (i a) = F.u.map a) (eqQ : d.map U = F.v.map F.Q)
    (L : List Request)
    (works : ∀ A : Diagram, Admits A L → Input ψ A → FiniteShell.Output ψ A)
    (b : Bool) (sat : Formula.satisfies ((q.map i).row (i F.n) U) (ask ψ L b)) :
    q.issued zW ψ ∧ (q.read zW ψ ↔ b = true) := by
  obtain ⟨D,e,m,ext,laws,old,h,hit⟩ := unpack zo ψ L b _ sat
  have eqrow : image_env_l d.map ((q.map i).row (i F.n) U) =
      (q.map F.u.map).row (F.u.map F.n) (F.v.map F.Q) := by
    have co : d.map ∘ i = F.u.map := funext base
    rw [Packet.image_row,eqQ,base F.n,Packet.comp,co]
  have matchRow : same ((q.map F.u.map).row (F.u.map F.n) (F.v.map F.Q))
      (image_env_l (e.composed d).map m) := by
    rw [←eqrow]
    exact fun j => congrArg d.map (h j)
  obtain ⟨issued,out⟩ := F.compare_packet ψ q nw real L works (e.composed d) m ext laws old matchRow
  refine ⟨issued,out.trans ?_⟩
  rw [←base q.y]
  exact d.mem.trans hit

set_option maxHeartbeats 1300000 in
theorem transfer_packet (C : M.Models ZFC) (hw : M.IsOmega w) (od : M.IsOrdinal Λ)
    (cof : CofinalCardinals C Λ) (L : Levy Z w Λ X₀ B S) (orig : Generic_d M B S B H)
    (po : F.π P = F.μ B) (ro : F.π R = F.μ S) (low : Levy zW F.n F.l A P R)
    (a : Packet M) (align : q.map F.π = a.map F.μ)
    (j : M.Domain → T.Domain) (ground : ∀ z, Gval_d M B S B H z (j z))
    (i : F.W.Domain → E.Domain) (under : ∀ z, Gval_d F.W P R P G z (i z))
    (U : T.Domain) (V : E.Domain) (origR : ReadsStar C w Λ B S H U)
    (lowR : ReadsStar F.cw F.n F.l P R G V) (D : List Request) (b : Bool) :
    Formula.satisfies ((a.map j).row (j w) U) (ask ψ D b) ↔
    Formula.satisfies ((q.map i).row (i F.n) V) (ask ψ D b) := by
  apply F.transfer C hw od cof L orig po ro low _ (ask_closed ψ D b)
  have check : ∀ {z t}, F.π t = F.μ z → F.Corresponds C (P:=P) (R:=R) (j z) (i t) :=
    fun {z t} eq => .inr ⟨z,t,eq,ground z,under t⟩
  exact Fin.cases (check F.omega) (Fin.cases (check (congrArg Packet.tree align))
    (Fin.cases (.inl ⟨origR,lowR⟩) (Fin.cases (check (congrArg Packet.p align))
    (Fin.cases (check (congrArg Packet.x align)) (Fin.cases (check (congrArg Packet.f align))
    (Fin.cases (check (congrArg Packet.g align)) (Fin.cases (check (congrArg Packet.β align))
    (Fin.cases (check (congrArg Packet.y align)) (fun t => t.elim0)))))))))

end TwinGround
#print axioms TwinGround.compare_signed
#print axioms TwinGround.transfer_packet
end UltimateL.Intro.WeakCollapse.Steel66
