import ColumnZhuSplitAvoidChain
import UltimateL_WoodinGHPathSequence
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.RouteCol.AvgTree
variable {M:Structure.{0}}(Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 3500000

include Z in
theorem zhu_strict_word_length {w Q s t n m:M.Domain}
    (hw:M.IsOmega w)(nw:M.mem n w)(mw:M.mem m w)
    (sf:M.IsSetFunctionFromTo J s n Q)(tf:M.IsSetFunctionFromTo J t m Q)
    (sub:M.MemberSubset s t)(ne:s≠t):M.mem n m:=by
  have nm:M.MemberSubset n m:=by
    intro i ni
    obtain ⟨v,_,iv⟩:=sf.2.2 i ni
    obtain ⟨p,pair,ps⟩:=iv
    exact tf.input_mem_of_pairMember ⟨p,pair,sub p ps⟩
  rcases KP.ordinal_trichotomy_l K ((hw.isOrdinal K).mem nw) ((hw.isOrdinal K).mem mw) with eq|lt|gt
  · subst m
    exact (ne (Z.1.eq_of_same_members _ _ fun p=>⟨sub p,fun pt=>by
      obtain ⟨i,in',v,vQ,pair⟩:=(fn0_of_function_l K tf).1 p pt
      obtain ⟨u,_,iu⟩:=sf.2.2 i in'
      obtain ⟨q,qu,qs⟩:=iu
      obtain rfl:=tf.1.2 i v u ⟨p,pair,pt⟩ ⟨q,qu,sub q qs⟩
      exact kpair_unique_l M Z.1 pair qu ▸ qs⟩)).elim
  · exact lt
  · exact (KP.mem_irrefl_d K m (nm m gt)).elim

include Z in
theorem zhu_growing_word_progress {w Q F T C H:M.Domain}
    (hw:M.IsOmega w)(fs:Fseq_space_d J w Q F)(tree:Tree_d F T)
    (sub:M.MemberSubset C T)(hf:M.IsSetFunctionFromTo J H w C)
    (grow:∀i j s t,M.SuccessorOf j i→Rd_entry_d i s H→Rd_entry_d j t H→M.MemberSubset s t∧s≠t):
    ∀i,M.mem i w→∀s,Rd_entry_d i s H→∀n,M.mem n w→M.IsSetFunctionFromTo J s n Q→M.MemberSubset i n:=by
  apply hw.induction (fun i=>∀s,Rd_entry_d i s H→∀n,M.mem n w→M.IsSetFunctionFromTo J s n Q→M.MemberSubset i n)
  · obtainₛ A,ar:=⟪i∈w | ∀s,rd_entry0_sat_l(i,s,H)→∀n∈w,
       Formula.satisfies_isFunctionFromTo_iff(s,n,Q)→i⊆n⟫ using J
    exact ⟨A,ar⟩
  · intro o oe _ _ _ _ _ k ko
    exact (oe k ko).elim
  · intro i iw ih j sj t jt m mw tf
    obtain ⟨s,sc,is⟩:=hf.2.2 i iw
    obtain ⟨n,nw,sf⟩:=(fs s).mp (tree.1 s (sub s sc))
    have step:=grow i j s t sj is jt
    have nm:=zhu_strict_word_length Z hw nw mw sf tf step.1 step.2
    have im:=gh_path_strict Z hw iw mw (ih s is n nw sf) nm
    intro k kj
    rcases (sj k).mp kj with ki|eq
    · exact ((hw.isOrdinal K).mem mw).transitive i im k ki
    · exact (Z.1.eq_of_same_members k i eq).symm▸im

include Z in
/-- An enumerably covered REAL projection cannot have a nonempty
real-splitting safe subset, even if ordinal branches are not counted. -/
theorem zhu_split_no_safe {w R α Q F T G E C:M.Domain}
    (real:Baire_d J w R)(dc:Dc_d J w)
    (pair:M.IsCartesianProduct J Q w α)
    (fs:Fseq_space_d J w Q F)(tree:Tree_d F T)
    (graph:∀s u v,ZhuSplit G s u v↔
      M.mem s T∧M.mem u T∧M.mem v T∧ZhuGrowSplit s u v)
    (en:M.IsSetFunctionFromTo J E w R)
    (cover:∀b x,M.IsSetFunctionFromTo J b w Q→Branch_d F T b→
      M.IsLeftFunctionProjection J x b w w→∃i,Rd_entry_d i x E)
    (sub:M.MemberSubset C T)
    (safe:∀s,M.mem s C→∃u,M.mem u C∧∃v,M.mem v C∧ZhuSplit G s u v):
    ∀s,¬M.mem s C:=by
  intro s sc
  have hw:=real.1
  obtain ⟨H,hf,step⟩:=zhu_split_avoid_chain Z real dc fs tree graph en sub sc safe
  have inc:=ZF.cc_increasing_of_successor_l J Z hw hf
    (fun i j a b sj ia jb=>(step i j a b sj ia jb).1)
  have prog:=zhu_growing_word_progress Z hw fs tree sub hf
    (fun i j a b sj ia jb=>⟨(step i j a b sj ia jb).1,(step i j a b sj ia jb).2.1⟩)
  have cof:∀i,M.mem i w→∃j s n,Rd_entry_d j s H∧M.mem i n∧M.IsSetFunctionFromTo J s n Q:=by
    intro i iw
    obtain ⟨j,sj,jw⟩:=hw.1.2 i iw
    obtain ⟨t,tc,jt⟩:=hf.2.2 j jw
    obtain ⟨n,nw,tf⟩:=(fs t).mp (tree.1 t (sub t tc))
    exact ⟨j,t,n,jt,prog j jw t jt n nw tf i sj.predecessor_mem,tf⟩
  obtain ⟨b,bf,bt,un⟩:=zhu_split_path_union Z hw fs tree hf sub inc cof
  obtain ⟨x,xp⟩:=avg_branch_left_exists Z pair bf
  obtain ⟨i,ix⟩:=cover b x bf bt xp
  have iw:=en.input_mem_of_pairMember ix
  obtain ⟨j,sj,jw⟩:=hw.1.2 i iw
  obtain ⟨a,_,ia⟩:=hf.2.2 i iw
  obtain ⟨t,_,jt⟩:=hf.2.2 j jw
  have miss:ZhuWordMiss t x:=(step i j a t sj ia jt).2.2 x ix
  exact zhu_no_miss_projection Z (fun q qt=>(un q).mpr ⟨j,t,jt,qt⟩) xp miss

#print axioms zhu_strict_word_length
#print axioms zhu_growing_word_progress
#print axioms zhu_split_no_safe
end UltimateL.RouteCol
