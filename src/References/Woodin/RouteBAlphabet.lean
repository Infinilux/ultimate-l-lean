import RouteBTaggedProjection

namespace UltimateL.HODSeat.RouteB
open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Descriptive InnerModel
open YesMetaZFC.SetTheory.LargeCardinal Definitional.Project
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
variable {w A P P' Q Q' H H' T x : M.Domain}

private theorem function_codomain {p n Q Q' : M.Domain}
    (fp : M.IsSetFunctionFromTo I p n Q) (sub : M.MemberSubset Q Q') :
    M.IsSetFunctionFromTo I p n Q' :=
  ⟨fp.1,fp.2.1,fun i inn => by
    obtain ⟨v,vq,iv⟩ := fp.2.2 i inn
    exact ⟨v,sub v vq,iv⟩⟩

private theorem function_of_subgraph {p q n m Q Q' : M.Domain}
    (fp : M.IsSetFunctionFromTo I p n Q) (fq : M.IsSetFunctionFromTo I q m Q')
    (pq : M.MemberSubset p q) : M.IsSetFunctionFromTo I p n Q' :=
  ⟨fp.1,fp.2.1,fun i inn => by
    obtain ⟨v,_,iv⟩ := fp.2.2 i inn
    obtain ⟨a,ia,ap⟩ := iv
    have iq : M.PairMember I i v q := ⟨a,ia,pq a ap⟩
    exact ⟨v,fq.output_mem_of_pairMember iq,⟨a,ia,ap⟩⟩⟩

theorem product_alphabet_inclusion (prod : M.IsCartesianProduct I Q A P)
    (prod' : M.IsCartesianProduct I Q' A P') (sub : M.MemberSubset P P') :
    M.MemberSubset Q Q' := by
  intro v vq
  obtain ⟨a,aa,b,bp,ab⟩ := (prod v).mp vq
  exact (prod' v).mpr ⟨a,aa,b,sub b bp,ab⟩

theorem common_space_inclusion (fs : Fseq_space_d I w Q H)
    (fs' : Fseq_space_d I w Q' H') (incl : M.MemberSubset Q Q') :
    M.MemberSubset H H' := by
  intro p ph
  obtain ⟨n,nw,fp⟩ := (fs p).mp ph
  exact (fs' p).mpr ⟨n,nw,function_codomain Z fp incl⟩

/-- A smaller alphabet tree is the literal same tree when its alphabet
is enlarged. A full branch cannot use letters not in the old alphabet. -/
theorem enlarge_tree (fs : Fseq_space_d I w Q H) (fs' : Fseq_space_d I w Q' H')
    (incl : M.MemberSubset Q Q') (tree : Tree_d H T) : Tree_d H' T := by
  refine ⟨fun p pt => common_space_inclusion Z fs fs' incl p (tree.1 p pt),?_⟩
  intro p pt s sh sp
  obtain ⟨n,nw,fp⟩ := (fs p).mp (tree.1 p pt)
  obtain ⟨m,mw,fs₀⟩ := (fs' s).mp sh
  exact tree.2 p pt s ((fs s).mpr ⟨m,mw,function_of_subgraph Z fs₀ fp sp⟩) sp

theorem enlarged_projection_eq (hw : M.IsOmega w)
    (fs : Fseq_space_d I w Q H) (fs' : Fseq_space_d I w Q' H')
    (incl : M.MemberSubset Q Q') (tree : Tree_d H T) :
    Tp_projection_d I w A Q H T x ↔ Tp_projection_d I w A Q' H' T x := by
  constructor
  · rintro ⟨q,fq,b,proj⟩
    refine ⟨q,function_codomain Z fq incl,fun p ph pq => ?_,proj⟩
    obtain ⟨n,nw,fp⟩ := (fs' p).mp ph
    exact b p ((fs p).mpr ⟨n,nw,function_of_subgraph Z fp fq pq⟩) pq
  · rintro ⟨q,fq,b,proj⟩
    have small : M.IsSetFunctionFromTo I q w Q := by
      refine ⟨fq.1,fq.2.1,fun i iw => ?_⟩
      obtain ⟨n,sn,nw⟩ := hw.1.2 i iw
      obtain ⟨p,fp,pr,_⟩ := ds_prefix_l I Z hw fq nw
      have pq := (ds_restrict_iff_l I fp fq.1).mp pr
      have pt := b p ((fs' p).mpr ⟨n,nw,fp⟩) pq
      obtain ⟨m,mw,fp'⟩ := (fs p).mp (tree.1 p pt)
      obtain rfl := Structure.IsDomainOf.eq Z.1 fp.2.1 fp'.2.1
      obtain ⟨v,vQ,iv⟩ := fp'.2.2 i sn.predecessor_mem
      obtain ⟨a,ia,ap⟩ := iv
      exact ⟨v,vQ,⟨a,ia,pq a ap⟩⟩
    exact ⟨q,small,fun p ph pq => b p (common_space_inclusion Z fs fs' incl p ph) pq,proj⟩

#print axioms enlarge_tree
#print axioms enlarged_projection_eq
end UltimateL.HODSeat.RouteB

