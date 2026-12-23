import UltimateL_WoodinGHDiagonalBound

/-! Regard an old tree as a tree on a larger alphabet, keeping
the set of nodes literally unchanged. No new branches appear. -/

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

variable {s t q m : M.Domain}

theorem gh_subword_range (sf : M.IsSetFunctionFromTo J s n A)
    (tf : M.IsSetFunctionFromTo J t m Q) (st : M.MemberSubset s t) :
    M.IsSetFunctionFromTo J s n Q := by
  refine ⟨sf.1,sf.2.1,?_⟩
  intro i h
  obtain ⟨v,_,p,iv,ps⟩ := sf.2.2 i h
  exact ⟨v,tf.output_mem_of_pairMember ⟨p,iv,st p ps⟩,p,iv,ps⟩

theorem gh_extend_tree (small : M.MemberSubset Q A)
    (fs : Fseq_space_d J w Q F) (hs : Fseq_space_d J w A H)
    (tree : Tree_d (M := M) F T) : Tree_d (M := M) H T := by
  constructor
  · intro s st
    obtain ⟨n,nw,sf⟩ := (fs s).mp (tree.1 s st)
    exact (hs s).mpr ⟨n,nw,sf.mono_target_l J small⟩
  intro s st t th ts
  obtain ⟨_,_,sf⟩ := (fs s).mp (tree.1 s st)
  obtain ⟨n,nw,tf⟩ := (hs t).mp th
  exact tree.2 s st t ((fs t).mpr ⟨n,nw,gh_subword_range Z tf sf ts⟩) ts

theorem gh_extend_projection (hw : M.IsOmega w) (small : M.MemberSubset Q A)
    (fs : Fseq_space_d J w Q F) (hs : Fseq_space_d J w A H)
    (tree : Tree_d (M := M) F T) :
    Tp_projection_d J w w A H T x ↔ Tp_projection_d J w w Q F T x := by
  constructor
  · rintro ⟨q,qf,path,left⟩
    have fq : M.IsSetFunctionFromTo J q w Q := by
      refine ⟨qf.1,qf.2.1,?_⟩
      intro i iw
      obtain ⟨m,suc,mw⟩ := hw.1.2 i iw
      obtain ⟨s,sf,cut,_⟩ := ds_prefix_l J Z hw qf mw
      have st := path s ((hs s).mpr ⟨m,mw,sf⟩) ((ds_restrict_iff_l J sf qf.1).mp cut)
      obtain ⟨_,_,sq⟩ := (fs s).mp (tree.1 s st)
      obtain ⟨v,_,iv⟩ := qf.2.2 i iw
      exact ⟨v,sq.output_mem_of_pairMember ((cut.2 i v).mpr ⟨suc.predecessor_mem,iv⟩),iv⟩
    refine ⟨q,fq,?_,left⟩
    intro s sf sub
    obtain ⟨n,nw,sn⟩ := (fs s).mp sf
    exact path s ((hs s).mpr ⟨n,nw,sn.mono_target_l J small⟩) sub
  rintro ⟨q,qf,path,left⟩
  refine ⟨q,qf.mono_target_l J small,?_,left⟩
  intro s sh sub
  obtain ⟨n,nw,sn⟩ := (hs s).mp sh
  exact path s ((fs s).mpr ⟨n,nw,gh_subword_range Z sn qf sub⟩) sub

theorem gh_extend_tree_code (hw : M.IsOmega w) (small : M.MemberSubset P η)
    (pr : M.IsCartesianProduct J Q w P) (fs : Fseq_space_d J w Q F)
    (big : M.IsCartesianProduct J A w η) (hs : Fseq_space_d J w A H)
    (tree : GhTreeCode Z w R Q F T Y) : GhTreeCode Z w R A H T Y := by
  have qa : M.MemberSubset Q A := by
    intro v vq
    obtain ⟨i,iw,j,jp,pair⟩ := (pr v).mp vq
    exact (big v).mpr ⟨i,iw,j,small j jp,pair⟩
  exact ⟨gh_extend_tree Z qa fs hs tree.1,fun x xr =>
    (gh_extend_projection Z hw qa fs hs tree.1).trans (tree.2 x xr)⟩

#print axioms gh_subword_range
#print axioms gh_extend_tree
#print axioms gh_extend_projection
#print axioms gh_extend_tree_code
end UltimateL.Intro.RankMarker
