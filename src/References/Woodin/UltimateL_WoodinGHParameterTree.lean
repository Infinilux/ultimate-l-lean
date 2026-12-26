import UltimateL_WoodinGHParameterSmall
import UltimateL_WoodinGHPathPair

/-! An explicit ordinary tree for either side of a clopen set. A node only promises an extension of its left coordinates; it need not choose extensions coherently. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax
variable {w R X Y T L V A B C D E F G H P Q S a b c d e f g h i j k l m n o p q r s t u v x y z
  a' b' c' x' y' u' v' z' : M.Domain}
variable (hw : M.IsOmega w) (real : Baire_d J w R) (idx : Kc_index_d J w f g)

def GhParameterClopen (w R B : M.Domain) : Prop :=
  ∀ x, M.mem x R → ∃ n, M.mem n w ∧
    ∀ y, M.mem y R → Initial (M:=M) n x y → (M.mem x B ↔ M.mem y B)

include real in
set_option maxHeartbeats 1900000 in
theorem gh_parameter_closed_tree (sub : M.MemberSubset B R)
    (loc : ∀ x, M.mem x R → ¬ M.mem x B → ∃ n, M.mem n w ∧
      ∀ y, M.mem y R → Initial (M:=M) n x y → ¬ M.mem y B) :
    GhOrdinaryProjection Z w w B := by
  obtainₛ Q,prod := ⟪w × w⟫ using J
  obtain ⟨H,words⟩ := ZF.fseq_space_exists_l J Z real.1 Q
  obtainₛ T,read := ⟪s ∈ H | ∃ y ∈ B, ∀ i p a b, rd_entry0_sat_l(i,p,s) →
    kpair0_sat_l(p,a,b) → rd_entry0_sat_l(i,a,y)⟫ using J
  refine ⟨Q,H,T,prod,words,⟨fun s st => ((read s).mp st).1,?_⟩,?_⟩
  · intro s st t th ts
    obtain ⟨_,y,yb,ext⟩ := (read s).mp st
    refine (read t).mpr ⟨th,y,yb,?_⟩
    rintro i p a b ⟨c,ip,ct⟩ ab
    exact ext i p a b ⟨c,ip,ts c ct⟩ ab
  intro x xf
  constructor
  · rintro ⟨q,qf,branch,left⟩
    apply Classical.byContradiction
    intro miss
    obtain ⟨n,nw,near⟩ := loc x ((real.2 x).mpr (fn0_function_l K xf)) miss
    obtain ⟨s,sf,cut,_⟩ := ds_prefix_l J Z real.1 qf nw
    have sq := (ds_restrict_iff_l J sf qf.1).mp cut
    obtain ⟨_,y,yb,ext⟩ := (read s).mp (branch s ((words s).mpr ⟨n,nw,sf⟩) sq)
    refine near y (sub y yb) ?_ yb
    intro i in' a ia
    obtain ⟨p,b,ip,ab⟩ := (left.2 i a).mp ia
    obtain ⟨v,_,c,iv,cs⟩ := sf.2.2 i in'
    obtain rfl := qf.1.2 i p v ip ⟨c,iv,sq c cs⟩
    exact ext i p a b ⟨c,iv,cs⟩ ab
  intro xb
  obtain ⟨q,fn,zip⟩ := td_zip_exists_l Z prod xf xf
  have left := gh_path_left Z xf xf zip
  refine ⟨q,fn0_function_l K fn,?_,left⟩
  intro s sh sq
  refine (read s).mpr ⟨sh,x,xb,?_⟩
  rintro i p a b ⟨c,ip,cs⟩ ab
  exact (left.2 i a).mpr ⟨p,b,⟨c,ip,sq c cs⟩,ab⟩

include real in
theorem gh_parameter_tree (sub : M.MemberSubset B R) (loc : GhParameterClopen (M:=M) w R B) :
    GhOrdinaryProjection Z w w B := by
  apply gh_parameter_closed_tree Z real sub
  intro x xr out
  obtain ⟨n,nw,near⟩ := loc x xr
  exact ⟨n,nw,fun y yr yy h => out ((near y yr yy).mpr h)⟩

include real in
theorem gh_parameter_trees (sub : M.MemberSubset B R) (loc : GhParameterClopen (M:=M) w R B) :
    GhTwoSuslin Z w R B := by
  obtainₛ N,read := ⟪x ∈ R | x ∉ B⟫
  have ow := real.1.isOrdinal K
  refine ⟨sub,N,w,w,read,ow,gh_parameter_tree Z real sub loc,ow,
    gh_parameter_tree Z real (fun x h => ((read x).mp h).1) ?_⟩
  intro x xr
  obtain ⟨n,nw,near⟩ := loc x xr
  refine ⟨n,nw,?_⟩
  intro y yr same
  exact (read x).trans ((and_congr (iff_of_true xr yr) (not_congr (near y yr same))).trans
    (read y).symm)

#print axioms gh_parameter_tree
#print axioms gh_parameter_trees
#print axioms gh_parameter_closed_tree
end UltimateL.Intro.RankMarker
