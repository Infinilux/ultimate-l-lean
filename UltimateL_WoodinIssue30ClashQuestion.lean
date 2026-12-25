import UltimateL_WoodinIssue30FactorBit
/-!
# A single first-order question about a new real of R*

Only the tree and the old row are parameters. The point is bound,
not a checked ground real or a guessed interpretation of a name.
-/
namespace UltimateL.Intro.WeakCollapse.Steel66
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
open Steel67 FiniteShell Relative ProductLevy
variable {M : Structure.{0}} {C : M.Models ZFC} {w Λ V b X Y pack : M.Domain}
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

open Ultra SmallStep
variable {N K : Structure.{0}} {e : FullMap M N} {j : M.Domain → K.Domain}
  {H G : N.Domain} {δ Q T γ P A R α : M.Domain}

namespace Window

def clashArgs (i : Fin 9) : Term 13 :=
  .bound (([4,5,6,7,8,9,10,11,0] : List (Fin 13)).get i)

noncomputable def clash (ψ : Rt_form_m 4) (l : List Request) (bit : Bool) :
    Formula 1 12 :=
  .existsE (.conj (.mem .newest (.bound 6))
    (.conj (tp_projection_m (.bound 4) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)
      ((ask ψ l (!bit)).bind clashArgs)))

theorem clash_closed (ψ : Rt_form_m 4) (l : List Request) (bit : Bool) :
    (clash ψ l bit).FreeClosed :=
  ⟨⟨rfl,rfl⟩,tp_projection_closed_l _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl,
    (Definitional.Formula.freeClosed_bind_iff_of_closed clashArgs
      (fun _ => rfl) _).mpr (ask_closed ψ l (!bit))⟩

def clashRow (a : Packet M) (w U Y D T : M.Domain) : Env M 12 :=
  (((a.row w U).push Y).push D).push T

def Clash (z : M.Models ZF) (ψ : Rt_form_m 4) (l : List Request) (bit : Bool)
    (a : Packet M) (w U Y D T : M.Domain) : Prop :=
  ∃ x, M.mem x U ∧ Tp_projection_d (kp_pair_l (ZF.modelsKP z)) w w Y D T x ∧
    Formula.satisfies (({a with y := x}).row w U) (ask ψ l (!bit))

theorem clash_sat (z : M.Models ZF) (ψ : Rt_form_m 4) (l : List Request) (bit : Bool)
    (a : Packet M) (w U Y D T : M.Domain) :
    Formula.satisfies (clashRow a w U Y D T) (clash ψ l bit) ↔
    Clash z ψ l bit a w U Y D T := by
  simp only [clash,Clash,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
    Formula.satisfies_mem_iff,tp_projection_sat_l (kp_pair_l (ZF.modelsKP z)) z.1,
    Formula.satisfies_bind]
  apply exists_congr
  intro x
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  exact Formula.closed_env_l _ (ask_closed ψ l (!bit)) (funext (Fin.cases rfl (Fin.cases rfl
    (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))))))))))

end Window
namespace TwinGround
variable (F : TwinGround M w Λ pack)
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
open Window Symmetric
variable (ψ : Rt_form_m 4) (q : Packet F.W)

set_option maxHeartbeats 1300000 in
theorem transfer_clash (C : M.Models ZFC) (hw : M.IsOmega w) (od : M.IsOrdinal Λ)
    (cof : CofinalCardinals C Λ) (L : Levy Z w Λ X₀ B S) (orig : Generic_d M B S B H)
    (po : F.π P = F.μ B) (ro : F.π R = F.μ S) (low : Levy zW F.n F.l A P R)
    (a : Packet M) (align : q.map F.π = a.map F.μ)
    (j : M.Domain → T.Domain) (ground : ∀ z, Gval_d M B S B H z (j z))
    (i : F.W.Domain → E.Domain) (under : ∀ z, Gval_d F.W P R P G z (i z))
    (U : T.Domain) (V : E.Domain) (origR : ReadsStar C w Λ B S H U)
    (lowR : ReadsStar F.cw F.n F.l P R G V)
    (Y D A₀ : M.Domain) (Y' D' A₁ : F.W.Domain)
    (ey : F.π Y' = F.μ Y) (ed : F.π D' = F.μ D) (et : F.π A₁ = F.μ A₀)
    (l : List Request) (bit : Bool) :
    Clash (preserves_zf_l (Levy.poset Z L) Z orig) ψ l bit (a.map j)
      (j w) U (j Y) (j D) (j A₀) ↔
    Clash (preserves_zf_l (Levy.poset zW low) zW (F.change_order low).2) ψ l bit
      (q.map i) (i F.n) V (i Y') (i D') (i A₁) := by
  rw [←clash_sat,←clash_sat]
  apply F.transfer C hw od cof L orig po ro low _ (clash_closed ψ l bit)
  have check : ∀ {z t}, F.π t = F.μ z → F.Corresponds C (P:=P) (R:=R) (j z) (i t) :=
    fun {z t} eq => .inr ⟨z,t,eq,ground z,under t⟩
  exact Fin.cases (check et) (Fin.cases (check ed) (Fin.cases (check ey)
    (Fin.cases (check F.omega) (Fin.cases (check (congrArg Packet.tree align))
    (Fin.cases (.inl ⟨origR,lowR⟩) (Fin.cases (check (congrArg Packet.p align))
    (Fin.cases (check (congrArg Packet.x align)) (Fin.cases (check (congrArg Packet.f align))
    (Fin.cases (check (congrArg Packet.g align)) (Fin.cases (check (congrArg Packet.β align))
    (Fin.cases (check (congrArg Packet.y align)) (fun t => t.elim0))))))))))))

end TwinGround
#print axioms TwinGround.transfer_clash
#print axioms Window.clash_closed
#print axioms Window.clash_sat
end UltimateL.Intro.WeakCollapse.Steel66
