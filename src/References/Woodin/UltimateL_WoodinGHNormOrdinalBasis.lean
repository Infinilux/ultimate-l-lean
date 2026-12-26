import UltimateL_WoodinGHReadyMapCode
import YesMetaZFC.SetTheory.InnerModel.OD.Parameters
import YesMetaZFC.SetTheory.Ord.Code.Natural

/-! A canonical arithmetic basis for continuous real codes. The usual
basis theorem allows an arbitrary injection of cylinder triples into
omega. Here that injection is the actual composite of three canonical
finite-word codes and two canonical natural-pair operations. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhNormBasisIndex / ghNormBasisIndex_m (w p k) in M using J :=
  ⟪∃ s t u v a b c d, kpair0_sat_l(p,s,v) ∧ kpair0_sat_l(v,t,u) ∧
    oc_seq_sat_l(w,s,a) ∧ oc_seq_sat_l(w,t,b) ∧ oc_seq_sat_l(w,u,c) ∧
    oc_pair_sat_l(b,c,d) ∧ oc_pair_sat_l(a,d,k)⟫

set_predicate GhNormArithmeticBasis / ghNormArithmeticBasis_m (w R T U V E d) in M using Z, J, Z.1 :=
  ⟪baire_sat_l(w,R) ∧ fseq_space_sat_l(w,w,T) ∧
    Formula.satisfies_isCartesianProduct_iff(U,T,T) ∧
    Formula.satisfies_isCartesianProduct_iff(V,T,U) ∧
    Formula.satisfies_isFunctionFromTo_iff(E,V,w) ∧
    (∀ p k, rd_entry0_sat_l(p,k,E) ↔ p ∈ V ∧ k ∈ w ∧ GhNormBasisIndex(w,p,k)) ∧
    Formula.satisfies_isEmpty_iff(d)⟫

include Z in
private theorem norm_basis_index_unique {w p k k' : M.Domain}
    (h : GhNormBasisIndex Z w p k) (h' : GhNormBasisIndex Z w p k') : k = k' := by
  obtain ⟨s,t,u,v,a,b,c,d,pv,vu,as',bt',cu',bd,ad⟩ := h
  obtain ⟨s',t',u',v',a',b',c',d',pv',vu',as'',bt'',cu'',bd',ad'⟩ := h'
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M pv pv'
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M vu vu'
  obtain rfl := oc_seq_unique_l J Z as' as''
  obtain rfl := oc_seq_unique_l J Z bt' bt''
  obtain rfl := oc_seq_unique_l J Z cu' cu''
  obtain rfl := oc_pair_unique_l J Z bd bd'
  exact oc_pair_unique_l J Z ad ad'

include Z in
private theorem norm_basis_index_injective {w p p' k : M.Domain} (hw : M.IsOmega w)
    (h : GhNormBasisIndex Z w p k) (h' : GhNormBasisIndex Z w p' k) : p = p' := by
  obtain ⟨s,t,u,v,a,b,c,d,pv,vu,as',bt',cu',bd,ad⟩ := h
  obtain ⟨s',t',u',v',a',b',c',d',pv',vu',as'',bt'',cu'',bd',ad'⟩ := h'
  obtain ⟨rfl,rfl⟩ := oc_pair_injective_l J Z ad ad'
  obtain ⟨rfl,rfl⟩ := oc_pair_injective_l J Z bd bd'
  obtain rfl := oc_seq_injective_l J Z hw as' as''
  obtain rfl := oc_seq_injective_l J Z hw bt' bt''
  obtain rfl := oc_seq_injective_l J Z hw cu' cu''
  obtain rfl := kpair_unique_l M Z.1 vu vu'
  exact kpair_unique_l M Z.1 pv pv'

include Z in
set_option maxHeartbeats 1800000 in
theorem gh_norm_arithmetic_basis {w R : M.Domain} (real : Baire_d J w R) :
    ∃ b : Basis M, b.Valid Z R ∧ GhNormArithmeticBasis Z b.w R b.T b.U b.V b.E b.d := by
  obtain ⟨T,words⟩ := ZF.fseq_space_exists_l J Z real.1 w
  obtain ⟨G,gn⟩ := gs_number_exists_l J Z real.1 words
  obtainₛ U,two := ⟪T × T⟫ using J
  obtainₛ V,three := ⟪T × U⟫ using J
  obtainₛ (point) E,fn,read := ⟪p ∈ V ↦ k ∈ w | GhNormBasisIndex(w,p,k)⟫ using J
  case value =>
    intro p pv
    obtain ⟨s,st,v,vu,ps⟩ := (three p).mp pv
    obtain ⟨t,tt,u,ut,vt⟩ := (two v).mp vu
    obtain ⟨a,aw,sa⟩ := gn.function.1.2.2 s st
    obtain ⟨b,bw,tb⟩ := gn.function.1.2.2 t tt
    obtain ⟨c,cw,uc⟩ := gn.function.1.2.2 u ut
    have ow := real.1.isOrdinal K
    obtain ⟨d,bd⟩ := oc_pair_exists_l J Z (ow.mem bw) (ow.mem cw)
    have dw := oc_pair_natural_l J Z real.1 bw cw bd
    obtain ⟨k,ad⟩ := oc_pair_exists_l J Z (ow.mem aw) (ow.mem dw)
    have kw := oc_pair_natural_l J Z real.1 aw dw ad
    have good : GhNormBasisIndex Z w p k :=
      ⟨s,t,u,v,a,b,c,d,ps,vt,((gn.codes s a).mp sa).2,((gn.codes t b).mp tb).2,
        ((gn.codes u c).mp uc).2,bd,ad⟩
    exact ⟨k,kw,good,fun _ h => norm_basis_index_unique Z good h⟩
  obtain ⟨d,empty,dw⟩ := real.1.1.1
  have index : M.IsSetInjectionFromTo J E V w := ⟨fn,fun p q k a b =>
    norm_basis_index_injective Z real.1 ((read p k).mp a).2 ((read q k).mp b).2⟩
  have row p k : Rd_entry_d p k E ↔ M.mem p V ∧ M.mem k w ∧ GhNormBasisIndex Z w p k :=
    ⟨fun h => ⟨((read p k).mp h).1,fn.output_mem_of_pairMember h,((read p k).mp h).2⟩,
      fun h => (read p k).mpr ⟨h.1,h.2.2⟩⟩
  exact ⟨⟨w,T,U,V,E,d⟩,⟨real,words,two,three,index,dw⟩,real,words,two,three,fn,row,empty⟩

include Z in
theorem gh_norm_arithmetic_basis_unique {w R T U V E d w' R' T' U' V' E' d' : M.Domain}
    (h : GhNormArithmeticBasis Z w R T U V E d)
    (h' : GhNormArithmeticBasis Z w' R' T' U' V' E' d') :
    w' = w ∧ R' = R ∧ T' = T ∧ U' = U ∧ V' = V ∧ E' = E ∧ d' = d := by
  obtain ⟨rw,ft,hu,hv,ef,er,ed⟩ := h
  obtain ⟨rw',ft',hu',hv',ef',er',ed'⟩ := h'
  obtain rfl := rw'.1.eq_l Z.1 rw.1
  obtain rfl := baire_unique_l J Z.1 rw' rw
  obtain rfl := Z.1.eq_of_same_members T' T (fun t => (ft' t).trans (ft t).symm)
  obtain rfl := Z.1.eq_of_same_members U' U (fun t => (hu' t).trans (hu t).symm)
  obtain rfl := Z.1.eq_of_same_members V' V (fun t => (hv' t).trans (hv t).symm)
  exact ⟨rfl,rfl,rfl,rfl,rfl,
    ef'.1.1.eq_of_pairMember_iff Z.1 ef.1.1 (fun p k => (er' p k).trans (er p k).symm),
    Z.1.eq_of_same_members d' d (fun t => iff_of_false (ed' t) (ed t))⟩

#print axioms gh_norm_arithmetic_basis
#print axioms gh_norm_arithmetic_basis_unique
end UltimateL.Intro.RankMarker
