import UltimateL_WoodinGHVoteEscape
import UltimateL_WoodinGHTreeUniform

/-! A nonempty ordinal tree projection has a real point definable
from the tree and ordinals. Minimize the two coordinates together,
so limits still project. No choice of a branch of each tree is assumed. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded
variable {w R E X Y D U A B C L P Q G H T W N F S f g a b c n i j r x y z η θ : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
open Pmax InnerModel.Relative

set_predicate GhProjectionPoint / ghProjectionPoint_m (w P T x) in M using J, Z.1 :=
  ⟪∃ Q I W, Formula.satisfies_isCartesianProduct_iff(Q,w,P) ∧
    Formula.satisfies_isRelation_iff(I) ∧
    (∀ i j, rd_entry0_sat_l(i,j,I) ↔ i ∈ w ∧ GhEqual(i,j)) ∧
    Formula.satisfies_isRelation_iff(W) ∧
    (∀ y z, rd_entry0_sat_l(y,z,W) ↔ GhPlayBranch(w,P,Q,T,y,z)) ∧
    (∃ z, GhPlayBranch(w,P,Q,T,x,z)) ∧ GhFirstLimit(w,W,I,I,x)⟫

include Z in
theorem gh_projection_point_unique (one : GhProjectionPoint Z w P T x)
    (two : GhProjectionPoint Z w P T y) : x = y := by
  obtain ⟨Q,I,W,pr,ir,idn,wr,read,⟨_,xf,_⟩,first⟩ := one
  obtain ⟨Q',I',W',pr',ir',idn',wr',read',⟨_,yf,_⟩,first'⟩ := two
  obtain rfl := Z.1.eq_of_same_members Q Q' fun q => (pr q).trans (pr' q).symm
  obtain rfl := ir.eq_of_pairMember_iff Z.1 ir' fun i j => (idn i j).trans (idn' i j).symm
  obtain rfl := wr.eq_of_pairMember_iff Z.1 wr' fun i j => (read i j).trans (read' i j).symm
  exact gh_first_limit_unique Z xf yf first first'

include real in
set_option maxHeartbeats 1500000 in
theorem gh_projection_point (op : M.IsOrdinal P) (pr : M.IsCartesianProduct J Q w P)
    (ne : ∃ y z, GhPlayBranch (M := M) w P Q T y z) :
    ∃ x, GhProjectionPoint Z w P T x ∧ ∃ z, GhPlayBranch (M := M) w P Q T x z := by
  obtain ⟨B,bs⟩ := ZF.exists_functionSpace Z J w P
  obtainₛ C,un := ⟪R ∪ B⟫
  obtainₛ W,rel,h := ⟪y,z ∈ C | GhPlayBranch(w,P,Q,T,y,z)⟫
  have read y z : Rd_entry_d y z W ↔ GhPlayBranch (M := M) w P Q T y z := by
    refine (h y z).trans ⟨fun t => t.2.2,fun t => ⟨?_,?_,t⟩⟩
    · exact (un y).mpr (.inl ((real.2 y).mpr (fn0_function_l K t.1)))
    · exact (un z).mpr (.inr ((bs z).mpr (fn0_function_l K t.2.1)))
  have ok y z (e : Rd_entry_d y z W) : Fn0_d w w y ∧ Fn0_d w P z :=
    let t := (read y z).mp e
    ⟨t.1,t.2.1⟩
  obtain ⟨I,fi,idn⟩ := fn0_identity_l K w
  have fn := fn0_function_l K fi
  have inj : M.IsSetInjectionFromTo J I w w :=
    ⟨fn,fun i j k ik jk => ((idn i k).mp ik).2.trans ((idn j k).mp jk).2.symm⟩
  obtain ⟨y,z,good⟩ := ne
  obtain ⟨x,t,xf,tf,first,near⟩ := gh_pair_limit Z real.1
    (fun i iw => (idn i i).mpr ⟨iw,rfl⟩) fn.1.2 (real.1.isOrdinal K)
    op inj ok ⟨y,z,(read y z).mpr good⟩
  have path : GhPlayBranch (M := M) w P Q T x t := by
    refine ⟨xf,tf,?_⟩
    intro n nw s v sf sx vf vt
    obtain ⟨a,b,e,xa,tb⟩ := near n nw
    obtain ⟨af,bf,run⟩ := (read a b).mp e
    exact run n nw s v sf (gh_agree_cut Z sf xf af sx (fun i hi c => (xa i hi c).symm))
      vf (gh_agree_cut Z vf tf bf vt (fun i hi c => (tb i hi c).symm))
  exact ⟨x,⟨Q,I,W,pr,fn.1.1,idn,rel.1,read,⟨t,path⟩,first⟩,t,path⟩

include real in
theorem gh_projection_point_ob (op : M.IsOrdinal P) (pr : M.IsCartesianProduct J Q w P)
    (space : Fseq_space_d J w Q H) (ot : Ob_d a T)
    (ne : ∃ y, M.mem y R ∧ Tp_projection_d J w w Q H T y) :
    ∃ x, M.mem x R ∧ Tp_projection_d J w w Q H T x ∧ Ob_d a x := by
  obtain ⟨y,yr,hit⟩ := ne
  obtain ⟨z,path⟩ := gh_play_branch Z pr space (fn0_of_function_l K ((real.2 y).mp yr)) hit
  obtain ⟨x,point,t,branch⟩ := gh_projection_point Z real op pr ⟨y,z,path⟩
  refine ⟨x,(real.2 x).mpr (fn0_function_l K branch.1),
    gh_play_projects_real Z real.1 pr space branch,?_⟩
  let φ : UnarySchema 3 := ⟨closedₛ ghProjectionPoint_m (.bound 1) (.bound 2) (.bound 3) .newest⟩
  let ρ : Env M 3 := ⟨fun i => [w,P,T].get i,fun _ => w⟩
  apply ob_closed_l Z a φ ρ (Fin.cases (ob_ordinal_l Z a (real.1.isOrdinal K))
    (Fin.cases (ob_ordinal_l Z a op) (Fin.cases ot (fun i => i.elim0))))
  intro b
  have law : φ.denote ρ b ↔ GhProjectionPoint Z w P T b := by
    simp only [φ,schema_eval,ghProjectionPoint_sat_l Z]
    rfl
  exact law.trans ⟨fun h => gh_projection_point_unique Z h point,fun e => e.symm ▸ point⟩

#print axioms gh_projection_point_ob
#print axioms gh_projection_point_unique
#print axioms gh_projection_point
end UltimateL.Intro.RankMarker
