import UltimateL_WoodinGHDiagonalTable
import UltimateL_WoodinGHIncidenceDerivation

/-! A sufficiently high chart produces an ordinary tree outside
the entire presented class. Beyond the alphabet of this diagonal
tree even the incidence matrix from the measure-cover theorem
cannot exist. -/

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

variable {I α κ : M.Domain}
    (th : Theta J R θ) (sub : M.MemberSubset A R) (seed : Seed (M := M) A R S)
    (all : ∀ x, La_d S x)

include real ad dc th sub seed all in
set_option maxHeartbeats 2000000 in
theorem gh_diagonal_of_nodes (at' : M.mem α θ)
    (pr : M.IsCartesianProduct J Q w α) (fs : Fseq_space_d J w Q F)
    (bound : ∀ Y, M.MemberSubset Y R → GhPresented Z w R θ Y → GhTreeOn Z w R Y α)
    (chart : GhNodeChart Z w R θ F) :
    ∃ E P, M.MemberSubset E R ∧ M.mem P θ ∧ GhOrdinaryProjection Z w P E ∧
      ¬ GhPresented Z w R θ E ∧ ¬ GhMeasureCover Z w R P := by
  obtain ⟨G,a,fn,onto,cols⟩ := chart
  obtain ⟨β,bt,small⟩ := gh_node_support_bound Z real ad dc th sub seed all fn onto cols
  obtain ⟨η,mx⟩ := Structure.IsOrdinalMaximum.exists_of_mem Z.1 th.1 at' bt
  have et := mx.mem at' bt
  have ae : M.MemberSubset α η := mx.left_mem_or_eq.elim
    (fun h => (th.1.mem et).transitive.memberSubset h) (fun e => e ▸ fun _ t => t)
  have be : M.MemberSubset β η := mx.right_mem_or_eq.elim
    (fun h => (th.1.mem et).transitive.memberSubset h) (fun e => e ▸ fun _ t => t)
  obtainₛ D,big := ⟪w × η⟫ using J
  obtain ⟨H,hs⟩ := ZF.fseq_space_exists_l J Z real.1 D
  obtain ⟨L,table⟩ := gh_diagonal_table Z real.1 (th.1.mem et) big hs fn onto (a := a) (by
    intro s sf
    obtain ⟨p,pb,h⟩ := small s sf
    exact ⟨p,be p pb,h⟩)
  apply gh_diagonal_omission Z real ad dc th et big hs table.1
  intro Y yr pres
  obtain ⟨Q',F',T,pr',fs',code⟩ := bound Y yr pres
  obtain rfl := Z.1.eq_of_same_members Q Q' fun y => (pr y).trans (pr' y).symm
  obtain rfl := Z.1.eq_of_same_members F F' fun s => (fs s).trans (fs' s).symm
  obtain ⟨x,xr,read⟩ := gh_node_table_reads Z table code.1.1
  exact ⟨x,xr,read.trans ((gh_extend_tree_code Z real.1 ae pr fs big hs code).2 x xr)⟩

include real ad dc th in
theorem gh_no_larger_cover (er : M.MemberSubset E R)
    (tree : GhOrdinaryProjection Z w P E) (miss : ¬ GhPresented Z w R θ E)
    (kt : M.mem κ θ) (le : M.MemberSubset P κ) : ¬ GhMeasureCover Z w R κ := by
  intro cover
  obtain ⟨Q,F,T,pr,fs,tr,proj⟩ := tree
  obtainₛ D,big := ⟪w × κ⟫ using J
  obtain ⟨H,hs⟩ := ZF.fseq_space_exists_l J Z real.1 D
  have code : GhTreeCode Z w R Q F T E :=
    ⟨tr,fun x xr => proj x (fn0_of_function_l K ((real.2 x).mp xr))⟩
  have ext := gh_extend_tree_code Z real.1 le pr fs big hs code
  exact miss (gh_wilson_tree Z dc real ad th kt big hs cover er ext.1 fun x xf =>
    ext.2 x ((real.2 x).mpr (fn0_function_l K xf)))

include real ad dc th sub seed all in
set_option maxHeartbeats 2200000 in
theorem gh_high_chart_diagonal (idx : Fseq_space_d J w w I) (mn : GhDegreeMinimum Z R I)
    (yr : M.MemberSubset Y R) (miss : ¬ GhPresented Z w R θ Y) :
    ∃ κ, M.mem κ θ ∧ ∀ K', M.mem K' θ → M.MemberSubset κ K' → GhDefinableChart Z w R θ K' →
      ∃ E P, M.MemberSubset E R ∧ M.mem P θ ∧ GhOrdinaryProjection Z w P E ∧
        ¬ GhPresented Z w R θ E ∧
        ∀ B, M.mem B θ → M.MemberSubset P B → ¬ GhMeasureCover Z w R B ∧ ¬ GhMatrix Z w R θ B := by
  obtain ⟨C,initial⟩ := gh_initial Z w R θ
  have cover := gh_initial_cover Z real ad dc th idx mn initial yr miss
  obtain ⟨α,at',bd⟩ := gh_common_projection_bound Z real ad dc sub seed all th initial cover
  obtainₛ Q,pr := ⟪w × α⟫ using J
  obtain ⟨F,fs⟩ := ZF.fseq_space_exists_l J Z real.1 Q
  obtain ⟨κ,i,kt,_,inj⟩ := gh_packed_letters Z pr real th at'
  refine ⟨κ,kt,?_⟩
  intro K' _ le chart
  obtain ⟨_,inc⟩ := ZF.exists_inclusionInjection Z J le
  obtain ⟨_,emb⟩ := ZF.exists_compositionInjection Z J inj inc
  have bound U (ur : M.MemberSubset U R) (pres : GhPresented Z w R θ U) : GhTreeOn Z w R U α := by
    obtain ⟨p,pa,D,H,T,prod,hs,code⟩ := bd U ((initial U).mpr ⟨ur,pres⟩)
    exact ⟨Q,F,T,pr,fs,gh_extend_tree_code Z real.1
      ((th.1.mem at').transitive.memberSubset pa) prod hs pr fs code⟩
  obtain ⟨E,P,er,pt,tree,no,_⟩ := gh_diagonal_of_nodes Z real ad dc th sub seed all at' pr fs
    bound (gh_node_chart Z fs emb chart)
  refine ⟨E,P,er,pt,tree,no,?_⟩
  intro B bt pb
  have fail := gh_no_larger_cover Z real ad dc th er tree no bt pb
  exact ⟨fail,fun matrix => fail (gh_incidence_cover Z real ad dc th bt matrix)⟩

#print axioms gh_diagonal_of_nodes
#print axioms gh_no_larger_cover
#print axioms gh_high_chart_diagonal
end UltimateL.Intro.RankMarker
