import UltimateL_ReflectChart
import UltimateL_WellFoundedHull

/-!
# Incompatible ground force certificates

A condition which fixes all parameters of the quotient cannot at the
same time force a counterexample. Only this countable model, obtained
after a common strengthening, needs a fresh generic through the condition.
-/
namespace UltimateL.CoveringInternal
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Prelim UltimateL.Maximality UltimateL.Sealing UltimateL.Intro
open UltimateL.CollapseTrace
universe u
variable {D : Structure.{u}} (C : D.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {k : Kind} {ω δ V P R κ p X Y Q T f b w : D.Domain}
    {φ : Matrix} {v : Fin 10 → D.Domain}

theorem countable_no_bad_chart
    (wf : WellFounded D.mem) (enum : Nat → D.Domain)
    (onto : Function.Surjective enum) (high : UnboundedInaccessibles C)
    (sc : SupercompactAt I δ) (tower : Tower I k ω δ V P R)
    (hp : D.mem p P) (tr : D.TransitiveSet X)
    (closed : ∀ a r, D.mem a P → Fn0_d a X r → D.mem r X)
    (table : Fe_table_d false X P X Y Q T)
    (box : ∀ t y, Rd_entry_d (M:=D) t y f → MatrixDirectedBox C φ κ y)
    (level : (k = .full → κ = δ ∨ D.IsCardinalSuccessor I κ ω) ∧
      (k = .countable → D.IsCardinalSuccessor I κ ω))
    (forced : ForcedChart D P R P p b X T f v)
    (nw : Name_d D P w)
    (rej : Rejects D P R P p φ (v 9) w) : False := by
  obtain ⟨J,gen,gp⟩ := internal_generic_l tower.order enum onto hp
    (fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) P (eq ▸ hp))
  obtain ⟨e,checks,_⟩ := check_map_l tower.order Z gen gp
  have ground x : Gval_d D P R P J x (e x) :=
    (gval_check_map_l tower.order Z gen gp e checks x _).mpr rfl
  obtain ⟨H,A,B,q,U,r,u,hH,chart,ta⟩ := forced.read Z tower.order gen e ground gp
  have sat := chart_maximality_with_inaccessibles C wf enum onto high sc tower gen
    (gen.upward p b gp forced.base forced.below) tr closed table e ground hH chart κ box level
  obtain ⟨x,wx⟩ := name_value_l (R:=R) (z:=P) (U:=J) nw
  obtain ⟨y,hy⟩ := sat x
  exact rejected_generic Z tower.order gen φ ta wx gp rej y hy

theorem reflect_reject {M : Structure.{u}}
    (j : D.Domain → M.Domain) (pe : Pe_d (M:=D) (N:=M) j)
    (rej : Rejects M (j P) (j R) (j P) (j p) φ (j b) (j w)) :
    Rejects D P R P p φ b w := by
  apply (elementary_force j pe (reject φ) φ.code.closed (argumentPair D b w)).mpr
  unfold argumentPair
  rw [image_env_push_l]
  exact rej

end UltimateL.CoveringInternal
