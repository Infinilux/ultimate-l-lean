import UltimateL_WoodinIssue30TwoCollapses
/-!
# Issue 30: the auxiliary support and the old real set in the two collapses

We add only two existential formulas to the finite reflection list.
The support comes from the ground. The actual tower-real set is
obtained, not assumed, and its members are exactly the ambient
real graphs that occur in the transitive collapse.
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


set_predicate HasSupport / hasSupport_m (a:3) bound in V using I, Z.1 :=
  ⟪∃ B X, Formula.satisfies_isOmega_iff(a[0] ) ∧ Fseq_space_d(a[0] ,a[0] ,B) ∧
    Formula.satisfies_isTransitive_iff(X) ∧ a[0] ⊆ X ∧ a[1] ⊆ X ∧ a[2] ⊆ X⟫

set_predicate HasReals / hasReals_m (a:1) bound in V using I, Z.1 :=
  ⟪∃ Q, Baire_d(a[0] ,Q)⟫

noncomputable def supportRequest : Lr_formula := ⟨3,hasSupport_m,hasSupport_m_freeClosed⟩
noncomputable def realRequest : Lr_formula := ⟨1,hasReals_m,hasReals_m_freeClosed⟩

namespace Collapses
variable {C} (D : Collapses C w X Y Φ)
def wLeft : D.left.Domain := ⟨w,D.ground.omega⟩
def wRight : D.right.Domain := ⟨w,D.tower.omega⟩

def args (T b c m n β B X : D.left.Domain) : Env D.left 9 :=
  ⟨fun i => [D.wLeft,B,T,b,c,m,n,β,X].get i,fun _ => T⟩

theorem support (hw : V.IsOmega w) (h : supportRequest ∈ Φ)
    (T b c m n β : D.left.Domain) :
    ∃ B X, Formula.satisfies (D.args T b c m n β B X) fromGround_m := by
  obtain ⟨t,pt⟩ := D.ground.value_l T.property
  obtain ⟨a,pa⟩ := D.ground.value_l β.property
  let ρ : Env D.left 3 := ⟨fun i => [D.wLeft,T,β].get i,fun _ => T⟩
  let η : Env V 3 := ⟨fun i => [w,t,a].get i,fun _ => w⟩
  have sat : Formula.satisfies ρ hasSupport_m := by
    apply (D.ground.sat_l Z hw h ρ η (Fin.cases (D.ground.omega_l Z hw)
      (Fin.cases pt (Fin.cases pa (fun i => i.elim0))))).mpr
    obtain ⟨B,sp⟩ := ZF.fseq_space_exists_l I Z hw w
    obtain ⟨X,tr,sw,st,sa⟩ := issue30_large_support Z w t a
    exact (hasSupport_sat_l C η).mpr ⟨B,X,hw,sp,tr,sw,st,sa⟩
  have kp := (KPi.models_iff_l.mp D.ground.native).1
  simp only [hasSupport_m,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
    Formula.satisfies_isOmega_iff,fseq_space_sat_l (kp_pair_l kp) kp.1,
    Formula.satisfies_isTransitive_iff,Formula.satisfies_subset_iff] at sat
  obtain ⟨B,X,p⟩ := sat
  refine ⟨B,X,?_⟩
  simp only [fromGround_m,Formula.satisfies_conj_iff,
    Formula.satisfies_isOmega_iff,fseq_space_sat_l (kp_pair_l kp) kp.1,
    Formula.satisfies_isTransitive_iff,Formula.satisfies_subset_iff]
  exact p

theorem real_space (hw : V.IsOmega w) (h : realRequest ∈ Φ) :
    ∃ Q : D.right.Domain,
      Formula.satisfies (⟨fun i => [D.wRight,Q].get i,fun _ => Q⟩ : Env D.right 2) actual_m ∧
      Baire_d (kp_pair_l (KPi.models_iff_l.mp D.tower.native).1) D.wRight Q := by
  let ρ : Env D.right 1 := ⟨fun _ => D.wRight,fun _ => D.wRight⟩
  let η : Env V 1 := ⟨fun _ => w,fun _ => w⟩
  have sat : Formula.satisfies ρ hasReals_m := by
    apply (D.tower.sat_l Z hw h ρ η (fun _ => D.tower.omega_l Z hw)).mpr
    exact (hasReals_sat_l C η).mpr (baire_exists_l I Z hw)
  have kp := (KPi.models_iff_l.mp D.tower.native).1
  simp only [hasReals_m,Formula.satisfies_exists_iff,baire_sat_l (kp_pair_l kp) kp.1] at sat
  obtain ⟨Q,hq⟩ := sat
  refine ⟨Q,?_,hq⟩
  simp only [actual_m,baire_sat_l (kp_pair_l kp) kp.1]
  exact hq

theorem tower_real (x : D.right.Domain) :
    Fn0_d (M:=D.right) D.wRight D.wRight x ↔ Fn0_d (M:=V) w w x.val := by
  let ρ : Env D.right 2 := ⟨fun i => [D.wRight,x].get i,fun _ => x⟩
  have kp := (KPi.models_iff_l.mp D.tower.native).1
  apply (fn0_sat_l kp.1 ρ (.bound 0) (.bound 0) (.bound 1)).symm.trans
  apply (delta0_image_l D.towerMap.map D.towerMap.inj D.towerMap.full
    (fn0_delta_l (.bound 0) (.bound 0) (.bound 1)) ρ).trans
  exact fn0_sat_l Z.1 (image_env_l D.towerMap.map ρ) (.bound 0) (.bound 0) (.bound 1)

theorem real_trace (hw : V.IsOmega w) (h : realRequest ∈ Φ) :
    ∃ Q : D.right.Domain,
      Formula.satisfies (⟨fun i => [D.wRight,Q].get i,fun _ => Q⟩ : Env D.right 2) actual_m ∧
      ∀ z, V.mem z Q.val ↔ V.mem z D.K ∧ Fn0_d (M:=V) w w z := by
  obtain ⟨Q,law,sp⟩ := D.real_space hw h
  have kp := (KPi.models_iff_l.mp D.tower.native).1
  refine ⟨Q,law,?_⟩
  intro z
  constructor
  · intro zq
    have zk := D.tower.trans _ Q.property _ zq
    exact ⟨zk,(D.tower_real ⟨z,zk⟩).mp (fn0_of_function_l kp ((sp.2 ⟨z,zk⟩).mp zq))⟩
  · rintro ⟨zk,fz⟩
    exact (sp.2 ⟨z,zk⟩).mpr (fn0_function_l kp ((D.tower_real ⟨z,zk⟩).mpr fz))

end Collapses

#print axioms Collapses.support
#print axioms Collapses.real_trace
end UltimateL.Intro.WeakCollapse.FiniteShell
