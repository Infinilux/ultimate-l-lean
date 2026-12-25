import UltimateL_WoodinIssue30SignedWindow
/-!
# The seven ground parameters of one comparison

The tree, condition, decoder parameters, position and query are all
tracked through the same maps. No proposed success set is a parameter.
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

structure Packet (M : Structure.{0}) where
  tree : M.Domain
  p : M.Domain
  x : M.Domain
  f : M.Domain
  g : M.Domain
  β : M.Domain
  y : M.Domain

namespace Packet
variable {N O : Structure.{0}} (a : Packet M)

def map (e : M.Domain → N.Domain) : Packet N :=
  ⟨e a.tree,e a.p,e a.x,e a.f,e a.g,e a.β,e a.y⟩

theorem comp (e : M.Domain → N.Domain) (d : N.Domain → O.Domain) :
    (a.map e).map d = a.map (d ∘ e) := rfl

def row (w U : M.Domain) : Env M 9 :=
  ⟨fun i => [w,a.tree,U,a.p,a.x,a.f,a.g,a.β,a.y].get i,fun _ => U⟩

theorem image_row (e : M.Domain → N.Domain) (w U : M.Domain) :
    image_env_l e (a.row w U) = (a.map e).row (e w) (e U) := by
  unfold image_env_l row
  rw [Env.mk.injEq]
  exact ⟨funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
    (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (fun i => i.elim0)))))))))),rfl⟩

variable (ψ : Rt_form_m 4)
local_alias "τ" => issue30FiniteSchema ψ
local_alias "σ" => issue30PointedSchema τ
local_alias "target" => issue30PositionSchema issue30VirtualSchema (issue30AddressSchema τ)

def read (z : M.Models ZF) (ψ : Rt_form_m 4) : Prop :=
  Issue30Read z σ target a.p a.tree a.x a.f a.g a.y

theorem read_elem (z : M.Models ZF) (u : N.Models ZF)
    {e : M.Domain → N.Domain} (el : Elementary e) :
    a.read z ψ ↔ (a.map e).read u ψ := by
  let ρ := a.row a.y a.y
  refine Iff.trans (issue30Read_sat_l z σ target (ZF.modelsKP z) ρ
    (.bound 3) (.bound 1) (.bound 4) (.bound 5) (.bound 6) (.bound 8)).symm ?_
  exact (el _ (issue30Read_m_freeClosed σ target _ _ _ _ _ _
    rfl rfl rfl rfl rfl rfl) ρ).trans
      (issue30Read_sat_l u σ target (ZF.modelsKP u) (image_env_l e ρ) _ _ _ _ _ _)

theorem real_elem (z : M.Models ZF) (u : N.Models ZF)
    {e : M.Domain → N.Domain} (el : Elementary e) (n : M.Domain) :
    Fn0_d (M:=M) n n a.y ↔ Fn0_d (M:=N) (e n) (e n) (a.map e).y := by
  let ρ := a.row n n
  refine Iff.trans (fn0_sat_l z.1 ρ (.bound 0) (.bound 0) (.bound 8)).symm ?_
  exact (el _ (fn0_m_freeClosed _ _ _ rfl rfl rfl) ρ).trans
      (fn0_sat_l u.1 (image_env_l e ρ) _ _ _)

end Packet
#print axioms Packet.read_elem
#print axioms Packet.real_elem
end UltimateL.Intro.WeakCollapse.Steel66
