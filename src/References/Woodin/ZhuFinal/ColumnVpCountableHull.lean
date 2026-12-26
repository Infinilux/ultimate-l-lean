import ColumnCountableUnionDC
import YesMetaZFC.SetTheory.CountableChain
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate OpHullStep / opHullStep_m (w F Ops P Q) in M :=
  ⟪P ⊆ Q ∧ ∀ f ∈ Ops,∀ s ∈ F,
    (∃ n ∈ w,Fn0_d(n,P,s)) → ∀ a,rd_entry0_sat_l(s,a,f) → a ∈ Q⟫
set_predicate CountedNonempty / countedNonempty_m (w P) in M using Z.1,J :=
  ⟪(∃ p ∈ P,⊤) ∧ Formula.satisfies_cardinalLessOrEqual_iff(P,w)⟫

include Z in
theorem countable_op_step {w Q F Ops P : M.Domain}
    (hw : M.IsOmega w) (space : Fseq_space_d J w Q F)
    (opc : M.CardinalLessOrEqual J Ops w) (opne : ∃ f,M.mem f Ops)
    (ops : ∀ f,M.mem f Ops → M.IsSetFunctionFromTo J f F Q)
    (sub : M.MemberSubset P Q) (ct : M.CardinalLessOrEqual J P w) :
    ∃ A,M.MemberSubset A Q ∧ M.CardinalLessOrEqual J A w ∧ OpHullStep (M:=M) w F Ops P A := by
  obtain ⟨F',fs⟩ := ZF.fseq_space_exists_l J Z hw P
  have fc := ZF.countable_fseq_l J Z hw ct fs
  have fsub : M.MemberSubset F' F := by
    intro s ss
    obtain ⟨n,nw,sf⟩ := (fs s).mp ss
    exact (space s).mpr ⟨n,nw,Structure.IsSetFunctionFromTo.mono_target_l J sf sub⟩
  obtain ⟨X,prod⟩ := ZF.exists_cartesianProduct Z J Ops F'
  have xc := ZF.countable_product_l J Z hw opc fc prod
  obtain ⟨f,fo⟩ := opne
  obtain ⟨o,oe,ow⟩ := hw.1.1
  have of' : M.mem o F' := (fs o).mpr ⟨o,ow,ds_empty_fun_l J oe⟩
  obtain ⟨p,fp⟩ := J.total f o
  have pX := (prod p).mpr ⟨f,fo,o,of',fp⟩
  obtainₛ (point) E,ef,er := ⟪p ∈ X ↦ a ∈ Q | ∃ f s,kpair0_sat_l(p,f,s) ∧ rd_entry0_sat_l(s,a,f)⟫ using J
  case value =>
    intro p px
    obtain ⟨f,fo,s,sf,fp⟩ := (prod p).mp px
    obtain ⟨a,aq,sa⟩ := (ops f fo).2.2 s (fsub s sf)
    exact ⟨a,aq,⟨f,s,fp,sa⟩,fun a' ⟨f',s',fp',sa'⟩=>by
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M fp fp'
      exact (ops f fo).1.2 _ _ _ sa sa'⟩
  obtain ⟨B,br⟩ := ZF.exists_range_of_setFunction Z J ef.1 ef.2.1
  have eb : M.IsSetFunctionFromTo J E X B := ⟨ef.1,ef.2.1,fun p px=>by
    obtain ⟨a,aq,pa⟩ := ef.2.2 p px; exact ⟨a,(br a).mpr ⟨p,pa⟩,pa⟩⟩
  obtain ⟨u,uf,uo⟩ := countable_nonempty_enum Z xc ⟨p,pX⟩
  obtain ⟨G,gf,gr⟩ := ZF.fseq_compose_l J Z eb uf
  have go : M.IsSetSurjectiveOnto J G w B := by
    intro a aB
    obtain ⟨p,pa⟩ := (br a).mp aB
    obtain ⟨i,iw,ip⟩ := uo p (ef.input_mem_of_pairMember pa)
    exact ⟨i,iw,(gr.2 i a).mpr ⟨p,ip,pa⟩⟩
  obtain ⟨k,ki,_⟩ := ZF.exists_rightInverseInjection_of_surjection_from_ordinal Z J (hw.isOrdinal K) gf go
  obtain ⟨A,ar⟩ := KP.exists_unionOfTwo K P B
  refine ⟨A,fun a aa=>((ar a).mp aa).elim (sub a) (fun ab=>by
    obtain ⟨p,pa⟩ := (br a).mp ab; exact ef.output_mem_of_pairMember pa),
    ZF.countable_union_two_l J Z hw ct ⟨k,ki⟩ ar,fun a ap=>(ar a).mpr (.inl ap),?_⟩
  intro f fo s sf ⟨n,nw,fn⟩ a sa
  have sF' : M.mem s F' := (fs s).mpr ⟨n,nw,fn0_function_l K fn⟩
  obtain ⟨p,ps⟩ := J.total f s
  have px := (prod p).mpr ⟨f,fo,s,sF',ps⟩
  exact (ar a).mpr (.inr ((br a).mpr ⟨p,(er p a).mpr ⟨px,f,s,ps,sa⟩⟩))

include Z in
theorem countable_op_hull {w Q F Ops P0 : M.Domain}
    (hw : M.IsOmega w) (dc : Dc_d J w) (space : Fseq_space_d J w Q F)
    (opc : M.CardinalLessOrEqual J Ops w) (opne : ∃ f,M.mem f Ops)
    (ops : ∀ f,M.mem f Ops → M.IsSetFunctionFromTo J f F Q)
    (sub : M.MemberSubset P0 Q) (ct : M.CardinalLessOrEqual J P0 w) (ne : ∃ a,M.mem a P0) :
    ∃ P e,M.MemberSubset P Q ∧ M.MemberSubset P0 P ∧
      M.IsSetFunctionFromTo J e w P ∧ M.IsSetSurjectiveOnto J e w P ∧ OpHullStep (M:=M) w F Ops P P := by
  obtainₛ D,dr := ⟪P ∈ 𝒫(Q) | CountedNonempty(w,P)⟫
  obtainₛ R,rr,er := ⟪P,A ∈ D | OpHullStep(w,F,Ops,P,A)⟫ using J
  obtain ⟨G,chain⟩ := dc D R P0 ((dr P0).mpr ⟨sub,ne.imp (fun _ h=>⟨h,True.intro⟩),ct⟩) (fun P pD=>by
    obtain ⟨ps,pne,pc⟩ := (dr P).mp pD
    obtain ⟨A,asub,ac,astep⟩ := countable_op_step Z hw space opc opne ops ps pc
    obtain ⟨p,pp⟩ := pne
    have aD := (dr A).mpr ⟨asub,⟨p,astep.1 p pp.1,True.intro⟩,ac⟩
    exact ⟨A,aD,(er P A).mpr ⟨pD,aD,astep⟩⟩)
  obtain ⟨P,e,ef,eo,pr⟩ := countable_union_dc_enum Z hw dc chain.1 (Q:=Q) (fun i a ia=>by
    obtain ⟨asub,ane,ac⟩ := (dr a).mp (chain.1.output_mem_of_pairMember ia)
    exact ⟨asub,countable_nonempty_enum Z ac (ane.imp (fun _ h=>h.1))⟩)
  have inc := ZF.cc_increasing_of_successor_l J Z hw chain.1
    (fun i j A B succ ia jb=>((er A B).mp (chain.2.2 i j A B succ ia jb)).2.2.1)
  have union : Cc_union_d J G P := by
    intro x
    exact (pr x).trans ⟨fun ⟨i,a,ia,xa⟩=>⟨i,a,ia,xa⟩,fun ⟨i,a,ia,xa⟩=>⟨i,a,ia,xa⟩⟩
  have pq : M.MemberSubset P Q := fun p pp=>by
    obtain ⟨i,a,ia,pa⟩ := (pr p).mp pp
    exact ((dr a).mp (chain.1.output_mem_of_pairMember ia)).1 p pa
  obtain ⟨o,oe,ow⟩ := hw.1.1
  refine ⟨P,e,pq,fun p pp=>(pr p).mpr ⟨o,P0,chain.2.1 o oe,pp⟩,ef,eo,fun _ h=>h,?_⟩
  intro f fo s sf ⟨n,nw,fn⟩ a sa
  obtain ⟨i,B,ib,sB⟩ := ZF.cc_fseq_bound_l J Z hw chain.1 inc union nw (fn0_function_l K fn)
  obtain ⟨j,succ,jw⟩ := hw.1.2 i (chain.1.input_mem_of_pairMember ib)
  obtain ⟨A,aD,ja⟩ := chain.1.2.2 j jw
  have step := ((er B A).mp (chain.2.2 i j B A succ ib ja)).2.2
  exact (pr a).mpr ⟨j,A,ja,step.2 f fo s sf ⟨n,nw,fn0_of_function_l K sB⟩ a sa⟩

#print axioms countable_op_hull
end UltimateL.RouteCol
