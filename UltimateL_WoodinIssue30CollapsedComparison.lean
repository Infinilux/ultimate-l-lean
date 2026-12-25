import UltimateL_WoodinIssue30CollapseReals
/-!
# Issue 30: return the same old set through a pair of actual collapses

The condition, seed reals, tree and ordinal are bounded-ground
parameters. The left reading set need not be in the small parameter
ground. Equality of all old powersets is neither assumed nor derived.
-/
namespace UltimateL.Intro.WeakCollapse.FiniteShell
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.RankMarker

variable {V : Structure.{0}} (C : V.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {w X Y : V.Domain} {Φ : List Lr_formula}


open Relative

def Enough (M : Structure.{0}) (L : List Request) : Prop :=
  Extensional M ∧ ∀ s, .law s ∈ L → ZF s → M.SatisfiesSentence s

namespace Collapses
variable {C} (D : Collapses C w X Y Φ)

def ComesBack (L : List Request) (ψ : Rt_form_m 4) (j : D.left.Domain → D.right.Domain) : Prop :=
  ∀ {M : Structure.{0}} (d : FullMap M V) (m : Env M 10), Enough M L →
    Formula.satisfies m (fromLeft_m ψ) →
    (∀ z, V.mem z (d.map (m.bound 3)) ↔ V.mem z D.K ∧ Fn0_d (M:=V) w w z) →
    ∀ T b c r s β : D.left.Domain,
      T.val = d.map (m.bound 2) → b.val = d.map (m.bound 4) → c.val = d.map (m.bound 5) →
      r.val = d.map (m.bound 6) → s.val = d.map (m.bound 7) → β.val = d.map (m.bound 8) →
      ∃ Q δ F : D.right.Domain,
        Q.val = d.map (m.bound 3) ∧ δ.val = d.map (m.bound 8) ∧ F.val = d.map (m.bound 9) ∧
        Formula.satisfies (⟨fun i => [δ,F,j β,j b,j T,j c,j r,j s,Q].get i,fun _ => F⟩ :
          Env D.right 9) (returned_m ψ)


set_option maxHeartbeats 2600000 in
theorem compare (hw : V.IsOmega w) {ψ : Rt_form_m 4} {L : List Request}
    (works : ∀ A : Diagram, Admits A L → Input ψ A → Output ψ A)
    (req : ∀ q ∈ L.map question, q ∈ Φ)
    (hs : supportRequest ∈ Φ) (hr : realRequest ∈ Φ) :
    ∃ j : D.left.Domain → D.right.Domain,
      (∀ x, Entry_d V x.val (j x).val D.J) ∧ D.ComesBack L ψ j := by
  obtain ⟨π,σ,j,pc,sc,triangle,ph,sh,jh⟩ := D.factors hw
  have keep : j D.wLeft = D.wRight := by
    apply Subtype.ext
    apply D.tower.inj_l (sh _)
    rw [triangle,D.ground.unique_l (ph D.wLeft) (D.ground.omega_l Z hw)]
    exact D.tower.omega_l Z hw
  obtain ⟨Q,actual,members⟩ := D.real_trace hw hr
  refine ⟨j,jh,?_⟩
  intro M d m laws left same T b c r s β ht hb hc hr' hs' hβ
  obtain ⟨B,X,ground⟩ := D.support hw hs T b c r s β
  have eq : Q.val = d.map (m.bound 3) :=
    Z.1.eq_of_same_members _ _ (fun z => (members z).trans (same z).symm)
  let A : Diagram := ⟨M,D.left,D.right,V,d,D.groundMap,D.towerMap,j,m,D.args T b c r s β B X,Q,D.J⟩
  have good : Input ψ A := by
    refine ⟨laws.1,(KPi.models_iff_l.mp D.ground.native).1.1,
      (KPi.models_iff_l.mp D.tower.native).1.1,Z.1,left,ground,?_,eq.symm,ht,?_,?_,?_⟩
    · change Formula.satisfies (⟨fun i => [j D.wLeft,Q].get i,fun _ => Q⟩ : Env D.right 2) actual_m
      rw [keep]
      exact actual
    · exact Fin.cases hb (Fin.cases hc (Fin.cases hr' (Fin.cases hs' (Fin.cases hβ
        (fun t => t.elim0)))))
    · exact (functionGraph_sat_l Z A.graph).mpr D.graph.1
    · exact fun z _ => (represents_sat_l Z (A.entry z)).mpr (jh z)
  have base : BaseLaws A L := fun l h ax => ⟨laws.2 _ h ax,Z.2 _ ax⟩
  have adm := via_factor C base (π:=π) (σ:=σ) (fun q h => pc q (req q h))
    (fun q h => sc q (req q h)) triangle
  obtain ⟨δ,F,out,hit,proof⟩ := works A adm good
  exact ⟨Q,δ,F,eq,out.symm,hit,proof⟩

end Collapses
#print axioms Collapses.compare
end UltimateL.Intro.WeakCollapse.FiniteShell
