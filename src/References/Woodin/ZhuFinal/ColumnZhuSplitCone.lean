import ColumnZhuSplitDown
import UBDerivedLiteralBranchTransport
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.RouteCol.AvgTree
open UltimateL.HODSeat.RelativeDegree.Vopenka
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 3500000

include Z in
theorem zhu_word_prefix {Q n m s t b:M.Domain}
    (sf:M.IsSetFunctionFromTo J s n Q)(tf:M.IsSetFunctionFromTo J t m Q)
    (bf:M.IsSetFunction J b)(sb:M.MemberSubset s b)(tb:M.MemberSubset t b)
    (nm:M.MemberSubset n m):M.MemberSubset s t:=by
  intro p ps
  obtain ⟨i,in',x,xQ,px⟩:=(fn0_of_function_l K sf).1 p ps
  obtain ⟨y,_,⟨q,qy,qt⟩⟩:=tf.2.2 i (nm i in')
  obtain rfl:=bf.2 i x y ⟨p,px,sb p ps⟩ ⟨q,qy,tb q qt⟩
  exact kpair_unique_l M Z.1 px qy ▸ qt

include Z in
theorem zhu_prefix_comparable {w Q F s t b:M.Domain}
    (hw:M.IsOmega w)(fs:Fseq_space_d J w Q F)(ss:M.mem s F)(tt:M.mem t F)
    (bf:M.IsSetFunction J b)(sb:M.MemberSubset s b)(tb:M.MemberSubset t b):
    M.MemberSubset s t∨M.MemberSubset t s:=by
  obtain ⟨n,nw,sf⟩:=(fs s).mp ss
  obtain ⟨m,mw,tf⟩:=(fs t).mp tt
  rcases KP.ordinal_trichotomy_l K ((hw.isOrdinal K).mem nw) ((hw.isOrdinal K).mem mw) with eq|lt|gt
  · exact .inl (zhu_word_prefix Z sf tf bf sb tb (fun i hi=>eq▸hi))
  · exact .inl (zhu_word_prefix Z sf tf bf sb tb (((hw.isOrdinal K).mem mw).transitive.memberSubset lt))
  · exact .inr (zhu_word_prefix Z tf sf bf tb sb (((hw.isOrdinal K).mem nw).transitive.memberSubset gt))

include Z in
theorem zhu_split_cone_tree {w Q F A s:M.Domain}
    (hw:M.IsOmega w)(fs:Fseq_space_d J w Q F)(tree:Tree_d F A)(ss:M.mem s F):
    ∃C,Tree_d F C∧∀t,M.mem t C↔
      M.mem t A∧(M.MemberSubset t s∨M.MemberSubset s t):=by
  obtainₛ C,cr:=⟪t∈A | t⊆s∨s⊆t⟫
  refine ⟨C,⟨fun t tc=>tree.1 t ((cr t).mp tc).1,?_⟩,cr⟩
  intro t tc u uf ut
  have ta:=((cr t).mp tc).1
  have ua:=tree.2 t ta u uf ut
  refine (cr u).mpr ⟨ua,?_⟩
  rcases ((cr t).mp tc).2 with ts|st
  · exact .inl (fun q qu=>ts q (ut q qu))
  · obtain ⟨n,nw,tf⟩:=(fs t).mp (tree.1 t ta)
    exact zhu_prefix_comparable Z hw fs uf ss tf.1 ut st

include Z in
theorem zhu_cone_branch_through {w Q F A C s b:M.Domain}
    (hw:M.IsOmega w)(fs:Fseq_space_d J w Q F)(ss:M.mem s F)
    (cf:∀t,M.mem t C↔M.mem t A∧(M.MemberSubset t s∨M.MemberSubset s t))
    (bf:M.IsSetFunctionFromTo J b w Q)(bt:Branch_d F C b):
    M.MemberSubset s b:=by
  obtain ⟨n,nw,sf⟩:=(fs s).mp ss
  obtain ⟨m,sm,mw⟩:=hw.1.2 n nw
  obtain ⟨t,tf,rt,_⟩:=ds_prefix_l J Z hw bf mw
  have tb: M.MemberSubset t b:=(ds_restrict_iff_l J tf bf.1).mp rt
  have tc:=bt t ((fs t).mpr ⟨m,mw,tf⟩) tb
  rcases ((cf t).mp tc).2 with ts|st
  · obtain ⟨v,_,⟨q,p,qt⟩⟩:=tf.2.2 n sm.predecessor_mem
    exact (KP.mem_irrefl_d K n (sf.input_mem_of_pairMember ⟨q,p,ts q qt⟩)).elim
  · exact fun q qs=>tb q (st q qs)

#print axioms zhu_word_prefix
#print axioms zhu_prefix_comparable
#print axioms zhu_split_cone_tree
#print axioms zhu_cone_branch_through
end UltimateL.RouteCol
