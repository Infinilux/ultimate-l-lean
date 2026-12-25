import UltimateL_WoodinIssue30ReflectedComparison
import YesMetaZFC.Model.SetTheory.LevyReflection.SmallImage
/-!
# Issue 30: construct the represented map between two small collapses

For the capture hull X and the factor image Y, only inclusion
X ⊆ Y is needed to form the actual ambient function graph.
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


structure Collapses (C : V.Models ZFC) (w X Y : V.Domain) (Φ : List Lr_formula) where
  W : V.Domain
  K : V.Domain
  P : V.Domain
  S : V.Domain
  J : V.Domain
  ground : Lr_map_d k w W P Φ
  tower : Lr_map_d k w K S Φ
  ontoW : V.IsSetBijectionFromTo I P W X
  ontoK : V.IsSetBijectionFromTo I S K Y
  graph : V.IsSetFunctionFromTo I J W K
  agree : ∀ x y, Entry_d V x y J ↔ V.mem x W ∧ ∃ z, Entry_d V x z P ∧ Entry_d V y z S

theorem make_collapses {W K P S : V.Domain}
    (ground : Lr_map_d k w W P Φ) (tower : Lr_map_d k w K S Φ)
    (ontoW : V.IsSetBijectionFromTo I P W X) (ontoK : V.IsSetBijectionFromTo I S K Y)
    (inc : V.MemberSubset X Y) :
    ∃ D : Collapses C w X Y Φ, D.W = W ∧ D.P = P ∧ D.K = K ∧ D.S = S := by
  obtainₛ (point) J, fn, graph := ⟪x ∈ W ↦ y ∈ K |
    ∃ z, entry_sat_l(x,z,P) ∧ entry_sat_l(y,z,S)⟫ using I
  case value =>
    intro x xw
    obtain ⟨z,xz⟩ := ground.value_l xw
    obtain ⟨y,yk,yz⟩ := ontoK.2 _ (inc _ (ontoW.1.1.output_mem_of_pairMember xz))
    refine ⟨y,yk,⟨z,xz,yz⟩,?_⟩
    rintro y' ⟨t,xt,yt⟩
    obtain rfl := ground.unique_l xz xt
    exact tower.inj_l yz yt
  exact ⟨⟨W,K,P,S,J,ground,tower,ontoW,ontoK,fn,graph⟩,rfl,rfl,rfl,rfl⟩

theorem collapse_hulls (hw : V.IsOmega w) {θ H c R b Q d U : V.Domain}
    (rank : V_d I θ H) (lim : V.IsLimitOrdinal θ) (high : V.mem w θ) (hered : H_d I θ H)
    (model : Smem_d I c H R) (refl' : ∀ q ∈ Φ, Lr_reflect_d q.2.val H)
    (first : Ssub_d I c b H R X Q) (el : Selem_d I w c b)
    (second : Ssub_d I c d H R Y U) (el' : Selem_d I w c d)
    (inc : V.MemberSubset X Y) (numbers : V.MemberSubset w X) (wx : V.mem w X) :
    Nonempty (Collapses C w X Y Φ) := by
  have tr := v_transitive_l I rank
  obtain ⟨W,P,ground,ontoW,_⟩ := ZFC.lr_map_of_hull_l C hw lim high hered tr model first el
    refl' numbers wx
  obtain ⟨K,S,tower,ontoK,_⟩ := ZFC.lr_map_of_hull_l C hw lim high hered tr model second el'
    refl' (fun i iw => inc _ (numbers _ iw)) (inc _ wx)
  obtain ⟨D,_⟩ := make_collapses C ground tower ontoW ontoK inc
  exact ⟨D⟩

namespace Collapses
variable {C} (D : Collapses C w X Y Φ)
noncomputable abbrev left := rt_model_l D.W D.ground.ne_l
noncomputable abbrev right := rt_model_l D.K D.tower.ne_l

def groundMap : FullMap D.left V :=
  ⟨Subtype.val,fun _ _ eq => Subtype.ext eq,rt_model_full_l D.ground.trans D.ground.ne_l⟩
def towerMap : FullMap D.right V :=
  ⟨Subtype.val,fun _ _ eq => Subtype.ext eq,rt_model_full_l D.tower.trans D.tower.ne_l⟩

theorem factors (hw : V.IsOmega w) :
    ∃ (π : D.left.Domain → V.Domain) (σ : D.right.Domain → V.Domain)
      (j : D.left.Domain → D.right.Domain),
      Correct Φ π ∧ Correct Φ σ ∧ (∀ x, σ (j x) = π x) ∧
      (∀ x, Entry_d V x.val (π x) D.P) ∧ (∀ y, Entry_d V y.val (σ y) D.S) ∧
      (∀ x, Entry_d V x.val (j x).val D.J) := by
  obtain ⟨π,ph⟩ := Classical.axiomOfChoice (fun x : D.left.Domain => D.ground.value_l x.property)
  obtain ⟨σ,sh⟩ := Classical.axiomOfChoice (fun y : D.right.Domain => D.tower.value_l y.property)
  have move (x : D.left.Domain) : ∃ y : D.right.Domain, Entry_d V x.val y.val D.J := by
    obtain ⟨y,yk,xy⟩ := D.graph.2.2 x.val x.property
    exact ⟨⟨y,yk⟩,xy⟩
  obtain ⟨j,graph⟩ := Classical.axiomOfChoice move
  refine ⟨π,σ,j,?_,?_,?_,ph,sh,graph⟩
  · intro q h ρ
    exact D.ground.sat_l Z hw h ρ (image_env_l π ρ) (fun _ => ph _)
  · intro q h ρ
    exact D.tower.sat_l Z hw h ρ (image_env_l σ ρ) (fun _ => sh _)
  · intro x
    obtain ⟨_,z,xz,yz⟩ := (D.agree _ _).mp (graph x)
    exact (D.tower.unique_l (sh _) yz).trans (D.ground.unique_l xz (ph x))
end Collapses

#print axioms collapse_hulls
#print axioms Collapses.factors
end UltimateL.Intro.WeakCollapse.FiniteShell
