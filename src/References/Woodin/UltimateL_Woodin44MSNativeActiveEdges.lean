import UltimateL_Woodin44MSWellfoundedCone

/-! The entire x-dependent active outgoing-edge graph read by the actual
MS system, simultaneously in the original same-real model. The omitted
empty measure word is NOT assigned a spurious ready coordinate. -/
namespace UltimateL.Woodin44.MSCandidate
open YesMetaZFC.SetTheory Definitional.Project InnerModel Descriptive Internal Pmax LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro.RankMarker
variable {N M : Structure.{0}} (W : N.Models ZF) (Z : M.Models ZF) (u : FullMap N M)
local_alias "I" => kp_pair_l (ZF.modelsKP W)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z

set_predicate MSNonemptyIndex / msNonemptyIndex_m (L h i) in M :=
  ⟪∃ t ∈ L, rd_entry0_sat_l(t,i,h) ∧ ∃ v, v ∈ t⟫

set_predicate MSNativeEdge / msNativeEdge_m (D bits used succ x i j) in N :=
  ⟪i ∈ used ∧ j ∈ used ∧ NativeCandidate(D,bits,x,i) ∧
    NativeCandidate(D,bits,x,j) ∧ rd_entry0_sat_l(i,j,succ)⟫

/-- Exact equivalence on all real inputs and all internal naturals.
All four fixed parameters D, bits, used, succ live in N; no part of
the high ultrapower chart is used in producing them. -/
theorem ms_joint_active_edges_original {w R : N.Domain} {P Q T Pool L h : M.Domain}
    (real : Baire_d I w R) (upper : Baire_d J (u.map w) (u.map R))
    (words : Fseq_space_d J (u.map w) Pool L)
    (num : M.IsSetInjectionFromTo J h L (u.map w)) :
    ∃ D bits used succ : N.Domain, ∀ x i j, N.mem x R → N.mem i w → N.mem j w →
      (MSNativeEdge D bits used succ x i j ↔
        MSCandidateStep (u.map w) P Q T Pool h (u.map x) (u.map i) (u.map j)) := by
  obtain ⟨D,bits,_,candidate⟩ := actual_ms_candidate_table_original W Z u (P:=P) (Q:=Q) (T:=T) real upper words num
  obtain ⟨succ,step⟩ := actual_ms_candidate_edges_original W Z u real upper num
  obtain ⟨id,bijection,_⟩ := ZF.exists_identityBijection W I w
  let w' := u.map w
  obtainₛ C,cr := ⟪i ∈ w' | MSNonemptyIndex(L,h,i)⟫
  obtain ⟨_,_,used,eq⟩ := gh_subset_of_countable_same_reals W Z u real upper
    (show N.CardinalLessOrEqual I w w from ⟨id,bijection⟩) (show M.MemberSubset C (u.map w) from fun i hi => ((cr i).mp hi).1)
  have nonempty {i} (iw : N.mem i w) : N.mem i used ↔ MSNonemptyIndex L h (u.map i) := by
    have pp : N.mem i used ↔ M.mem (u.map i) C := eq ▸ u.mem.symm
    exact pp.trans ((cr _).trans ⟨And.right,fun h => ⟨u.mem.mpr iw,h⟩⟩)
  refine ⟨D,bits,used,succ,?_⟩
  intro x i j xR iw jw
  constructor
  · rintro ⟨iu,ju,ic,jc,ij⟩
    obtain ⟨t,tL,ti,tn⟩ := (nonempty iw).mp iu
    obtain ⟨t',t'L,tj,tn'⟩ := (nonempty jw).mp ju
    obtain ⟨k,kw,kt⟩ := (words t).mp tL
    obtain ⟨l,lw,lt⟩ := (words t').mp t'L
    have kt' := fn0_of_function_l K kt
    have lt' := fn0_of_function_l K lt
    obtain ⟨a,av⟩ := tn
    obtain ⟨p,q,ap⟩ := kt.1.1 a av
    have pa : Rd_entry_d p q t := ⟨a,ap,av⟩
    obtain ⟨n,nw,sn⟩ := upper.1.exists_predecessor_of_mem_of_nonempty Z kw ⟨p,kt.input_mem_of_pairMember pa⟩
    obtain ⟨V,_,nV⟩ := kt.2.2 n sn.predecessor_mem
    obtain ⟨suc,sub⟩ := (tree_step_iff_l J Z upper.1 kw lw kt lt).mp ((step i j t t' ti tj).mp ij)
    obtain ⟨U,_,kU⟩ := lt.2.2 k suc.predecessor_mem
    exact ⟨t,t',n,k,V,U,⟨u.mem.mpr iw,ti,k,kw,sn,kt',nV,(candidate i x iw xR t ti).mp ic⟩,
      ⟨u.mem.mpr jw,tj,l,lw,suc,lt',kU,(candidate j x jw xR t' tj).mp jc⟩,sn,sub⟩
  · rintro ⟨t,t',n,m,V,U,⟨_,ti,k,kw,kn,kt,nV,ct⟩,⟨_,tj,l,lw,lm,lt,mU,ct'⟩,mn,sub⟩
    obtain ⟨a,_,av⟩ := nV
    obtain ⟨b,_,bt⟩ := mU
    have km := kn.eq Z.1 mn
    subst m
    have ij := (tree_step_iff_l J Z upper.1 kw lw (fn0_function_l K kt) (fn0_function_l K lt)).mpr ⟨lm,sub⟩
    exact ⟨(nonempty iw).mpr ⟨t,num.1.input_mem_of_pairMember ti,ti,a,av⟩,
      (nonempty jw).mpr ⟨t',num.1.input_mem_of_pairMember tj,tj,b,bt⟩,
      (candidate i x iw xR t ti).mpr ct,(candidate j x jw xR t' tj).mpr ct',
      (step i j t t' ti tj).mpr ij⟩

#print axioms ms_joint_active_edges_original
end UltimateL.Woodin44.MSCandidate
