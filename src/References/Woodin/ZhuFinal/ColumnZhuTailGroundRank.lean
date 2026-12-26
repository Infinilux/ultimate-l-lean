import ColumnZhuVariableProbeTerminal
import UBDerivedCofinalWoodinTail

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M:Structure.{0}} (CM:M.Models ZFC)
local_alias "Z"=>ZFC.models_zf_l CM
local_alias "I"=>kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 5000000

/-- All genuine cofinal tail products and their new continuation
packets lie in the SAME predetermined inaccessible rank above λ.
The proof uses their actual finite support graph read, not a
bound on arbitrary forcing names. -/
theorem zhu_tail_ground_rank
    {w lam m Vm η U P R deck a:M.Domain}
    (hw:M.IsOmega w) (wm:M.mem w m) (lm:M.mem lam m)
    (reg:M.IsRegularCardinal I m) (rank:V_d I m Vm)
    (heights:M.IsSetFunctionFromTo I η w U)
    (below:∀i κ,Rd_entry_d i κ η→M.mem κ lam)
    (ol:M.IsOrdinal lam)
    (prod:Fp_product_d Z w η P R)
    (deckM:M.mem deck Vm) (packet:KPair_d M a η deck):
    M.mem η Vm ∧ M.mem P Vm ∧ M.mem a Vm ∧ M.mem lam Vm ∧
      M.IsSetFunctionFromTo I η w lam ∧ ∃ R0,M.mem R0 Vm ∧ Fp_product_d Z w η P R0:=by
  have lim:=reg.isLimitOrdinal
  have wV:=ZF.v_ordinal_mem_l I Z rank wm
  have lV:=ZF.v_ordinal_mem_l I Z rank lm
  obtain ⟨WL,wp⟩:=ZF.exists_cartesianProduct Z I w lam
  have WLm:=ZF.v_product_mem_l I Z rank lim wV lV wp
  have etaM:=v_subset_mem_l I rank WLm (fun p hp=>by
    obtain ⟨i,δ,pair⟩:=heights.1.1 p hp
    have e:Rd_entry_d i δ η:=⟨p,pair,hp⟩
    exact (wp p).mpr ⟨i,heights.input_mem_of_pairMember e,δ,below i δ e,pair⟩)
  obtain ⟨A,fsA⟩:=ZF.fseq_space_exists_l I Z hw lam
  have Am:=ZF.v_fseq_mem_l I Z rank lim hw wV lV fsA
  obtain ⟨B,fsB⟩:=ZF.fseq_space_exists_l I Z hw A
  have Bm:=ZF.v_fseq_mem_l I Z rank lim hw wV Am fsB
  have pm:=v_subset_mem_l I rank Bm (fun p hp=>by
    obtain ⟨n,nw,row⟩:=(prod.conditions p).mp hp
    refine (fsB p).mpr ⟨n,nw,row.function,row.domain,?_⟩
    intro i hi
    obtain ⟨s,is⟩:=(row.domain i).mp hi
    obtain ⟨δ,k,ie,kw,fn⟩:=row.coordinates i s is
    refine ⟨s,(fsA s).mpr ⟨k,kw,fn.1,fn.2.1,?_⟩,is⟩
    intro j hj
    obtain ⟨x,xd,jx⟩:=fn.2.2 j hj
    exact ⟨x,ol.transitive δ (below i δ ie) x xd,jx⟩)
  obtain ⟨PP,pp⟩:=ZF.exists_cartesianProduct Z I P P
  have PPm:=ZF.v_product_mem_l I Z rank lim pm pm pp
  obtain ⟨R0,ri⟩:=KP.intersection_exists_d (ZF.modelsKP Z) R PP
  have rm:=v_subset_mem_l I rank PPm (fun t ht=>((ri t).mp ht).2)
  have ro:∀p q,Rd_entry_d p q R0↔Rd_entry_d p q R:=by
    intro p q
    constructor
    · rintro ⟨t,pair,ht⟩
      exact ⟨t,pair,((ri t).mp ht).1⟩
    · rintro ⟨t,pair,ht⟩
      have pq:=(prod.order p q).mp ⟨t,pair,ht⟩
      exact ⟨t,pair,(ri t).mpr ⟨ht,(pp t).mpr ⟨p,pq.1,q,pq.2.1,pair⟩⟩⟩
  have am:=ZF.v_kpair_mem_l Z lim rank etaM deckM packet
  refine ⟨etaM,pm,am,lV,⟨heights.1,heights.2.1,?_⟩,R0,rm,⟨prod.conditions,fun p q=>(ro p q).trans (prod.order p q)⟩⟩
  intro i iw
  obtain ⟨δ,_,ie⟩:=heights.2.2 i iw
  exact ⟨δ,below i δ ie,ie⟩

#print axioms zhu_tail_ground_rank
end UltimateL.RouteCol
