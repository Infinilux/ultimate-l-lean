import UltimateL_WoodinGHWoodinExtensionLos
import YesMetaZFC.Model.Forcing.Iteration.Names.Generic

/-! Fixed canonical context for first-stage Łoś: the actual generic set
followed by the checked ground objects. Its value cannot accidentally
be an unrelated new object, and is independent of the choices of
filter condition for checks or literal representative names. -/
namespace UltimateL.Intro.RankMarker.WoodinProduct.Hod
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal
universe u
variable {N : Structure.{u}} (V : N.Models ZF)
set_option maxHeartbeats 2400000

def MarkedTruth (B O z : N.Domain) (G : N.Domain → Prop) {n : Nat}
    (φ : Formula 1 (n+1)) (v : Fin n → N.Domain) : Prop :=
  let E := extension_l N V B O z G
  ∃ (j : N.Domain → E.Domain) (Y : E.Domain), (∀ a, Gval_d N B O z G a (j a)) ∧
    (∀ t, E.mem t Y ↔ ∃ p, G p ∧ j p=t) ∧
    Formula.satisfies ⟨Fin.cases Y (fun i => j (v i)),fun _ => j B⟩ φ

theorem marked_truth_names {B O z b γ : N.Domain} {G : N.Domain → Prop}
    (ord : Cond_order_d N B O z) (gen : Generic_d N B O z G) (bg : G b)
    (gn : Gname_d B b γ) {n : Nat} (φ : Formula 1 (n+1)) (fc : φ.FreeClosed)
    (v t : Fin n → N.Domain) (ch : ∀ i, Check_d N b (v i) (t i)) :
    MarkedTruth V B O z G φ v ↔ NameTruth V B O z G φ (Fin.cases γ t) := by
  let E := extension_l N V B O z G
  let W := preserves_zf_l ord V gen
  obtain ⟨j,ck,_,_⟩ := check_map_l ord V gen bg
  obtain ⟨Y,yv⟩ := name_value_l (R:=O) (z:=z) (U:=G) gn.1
  have mems (s : E.Domain) := gname_value_l V ord gen gn yv j ck s
  have checked (a : N.Domain) := (gval_check_map_l ord V gen bg j ck a (j a)).mpr rfl
  let η : Env E (n+1) := ⟨Fin.cases Y (fun i => j (v i)),fun _ => j B⟩
  have kv : ∀ i, Qval_d N B O z G (Fin.cases γ t i) (η.bound i) := Fin.cases yv (fun i => ck _ _ (ch i))
  constructor
  · rintro ⟨k,Y',kg,ys,yes⟩
    have keq : j=k := funext fun a => (gval_check_map_l ord V gen bg j ck a (k a)).mp (kg a)
    subst k
    have yEq : Y'=Y := W.1.eq_of_same_members Y' Y (fun a => (ys a).trans (mems a).symm)
    rw [yEq] at yes
    exact ⟨η,kv,yes⟩
  · rintro ⟨ξ,xv,yes⟩
    have eq : ξ.bound=η.bound := funext fun i => qval_unique_l (xv i) (kv i)
    exact ⟨j,Y,checked,mems,(Formula.closed_env_l φ fc eq).mp yes⟩

#print axioms marked_truth_names
end UltimateL.Intro.RankMarker.WoodinProduct.Hod
