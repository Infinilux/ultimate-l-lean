import ColumnSmallTreeEnvelope

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "K₁" => ZF.models_kpi_l Z
set_option maxHeartbeats 2400000

/-- The actual paired-word tree has a wellorderably small transitive
envelope. Every potential infinite branch is a subset of the SAME
envelope, irrespective of which reals it projects. -/
theorem small_tree_envelope {w κ α Q F T : M.Domain}
    (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal I w κ)
    (subw : M.MemberSubset w κ) (suba : M.MemberSubset α κ)
    (pair : M.IsCartesianProduct I Q w α) (fs : Fseq_space_d I w Q F) (tree : Tree_d F T) :
    ∃C,M.TransitiveSet C∧M.CardinalLessOrEqual I C κ∧M.mem Q C∧M.mem T C∧
      ∀q,M.IsSetFunctionFromTo I q w Q→M.MemberSubset q C := by
  obtain ⟨D,dt,ds,kd,qp⟩ := small_kpair_envelope Z hw inf inf.1.1.transitive
    (ZF.exists_inclusionInjection Z I (show M.MemberSubset κ κ from fun _ h=>h))
  have qD : M.MemberSubset Q D := by
    intro p pq
    obtain ⟨i,iw,j,ja,h⟩:=(pair p).mp pq
    exact qp i j p (subw i iw) (suba j ja) h
  obtain ⟨B,bt,bs,db,bp⟩:=small_kpair_envelope Z hw inf dt ds
  have branch q (fn:M.IsSetFunctionFromTo I q w Q) : M.MemberSubset q B := by
    intro p pq
    obtain ⟨i,a,pa⟩:=fn.1.1 p pq
    have ia:Rd_entry_d i a q:=⟨p,pa,pq⟩
    exact bp i a p (kd i (subw i (fn.input_mem_of_pairMember ia))) (qD a (fn.output_mem_of_pairMember ia)) pa
  have fB s (ss:M.mem s F):M.MemberSubset s B:=by
    obtain ⟨n,nw,fn⟩:=(fs s).mp ss
    intro p ps
    obtain ⟨i,a,pa⟩:=fn.1.1 p ps
    have ia:Rd_entry_d i a s:=⟨p,pa,ps⟩
    exact bp i a p (kd i (subw i (hw.transitive K n nw i (fn.input_mem_of_pairMember ia))))
      (qD a (fn.output_mem_of_pairMember ia)) pa
  have qsmall:=ZF.infinite_product_l I Z hw inf (ZF.exists_inclusionInjection Z I subw)
    (ZF.exists_inclusionInjection Z I suba) pair
  have fsmall:=ZF.fseq_bound_l I Z hw inf qsmall fs
  obtain ⟨C,ct,cs,bc,fc⟩:=small_family_envelope Z hw inf bt bs fsmall fB
  obtain ⟨C',ct',cs',cc,qc⟩:=small_single_envelope Z hw inf ct cs
    (show M.MemberSubset Q C from fun p pq=>bc p (db p (qD p pq)))
  obtain ⟨V,vt,vs,cv,tv⟩:=small_single_envelope Z hw inf ct' cs'
    (show M.MemberSubset T C' from fun p pt=>cc p (fc p (tree.1 p pt)))
  exact ⟨V,vt,vs,cv Q qc,tv,fun q fn p pq=>cv p (cc p (bc p (branch q fn p pq)))⟩


#print axioms small_tree_envelope

end UltimateL.RouteCol
