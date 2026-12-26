import ColumnZhuSplitHistory
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker
variable {M:Structure.{0}}(Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 3000000

set_predicate ZhuSplitRemove / zhuSplitRemove_m (η U F s i) in M :=
  ⟪i∈η∧(∃A∈U,rd_entry0_sat_l(i,A,F)∧s∉A)∧
    ∀j∈i,∀A∈U,rd_entry0_sat_l(j,A,F)→s∈A⟫

include Z in
theorem zhu_split_removal_rank {T G U η F j C:M.Domain}
    (ord:M.IsOrdinal η)(his:ZhuSplitHistory Z T G U η F)
    (jc:Rd_entry_d j C F)(empty:∀s,¬M.mem s C):
    ∃k,M.IsSetFunctionFromTo J k T η∧
      ∀s i,Rd_entry_d s i k→ZhuSplitRemove η U F s i:=by
  obtainₛ (point) k,kf,read:=⟪s∈T ↦ i∈η | ZhuSplitRemove(η,U,F,s,i)⟫ using J
  case value =>
    intro s st
    obtainₛ A,ar:=⟪i∈η | ∃B∈U,rd_entry0_sat_l(i,B,F)∧s∉B⟫
    have ja:M.mem j A:=(ar j).mpr ⟨his.1.input_mem_of_pairMember jc,C,
      his.1.output_mem_of_pairMember jc,jc,empty s⟩
    obtain ⟨i,ia,min⟩:=KP.mem_minimal_exists_d K ⟨j,ja⟩
    have iη:=((ar i).mp ia).1
    have r:ZhuSplitRemove η U F s i:=by
      refine ⟨iη,((ar i).mp ia).2,?_⟩
      intro a ai B bu ab
      apply Classical.byContradiction
      intro not
      exact min a ((ar a).mpr ⟨ord.transitive i iη a ai,B,bu,ab,not⟩) ai
    refine ⟨i,iη,r,?_⟩
    intro a ra
    rcases KP.ordinal_trichotomy_l K (ord.mem ra.1) (ord.mem iη) with eq|ai|ia'
    · exact eq.symm
    · obtain ⟨B,bu,ab,not⟩:=ra.2.1
      exact (not (r.2.2 a ai B bu ab)).elim
    · obtain ⟨B,bu,ib,not⟩:=r.2.1
      exact (not (ra.2.2 i ia' B bu ib)).elim
  exact ⟨k,kf,fun s i si=>((read s i).mp si).2⟩

theorem zhu_split_rank_row {T G U η F s i j A:M.Domain}
    (ord:M.IsOrdinal η)(his:ZhuSplitHistory Z T G U η F)
    (remove:ZhuSplitRemove η U F s i)(ja:Rd_entry_d j A F):
    M.mem s A↔M.mem j i:=by
  have jη:=his.1.input_mem_of_pairMember ja
  have au:=his.1.output_mem_of_pairMember ja
  refine ⟨?_,fun ji=>remove.2.2 j ji A au ja⟩
  intro sa
  obtain ⟨B,bu,ib,nb⟩:=remove.2.1
  rcases KP.ordinal_trichotomy_l K (ord.mem jη) (ord.mem remove.1) with eq|ji|ij
  · exact (nb (his.1.1.2 i _ _ (eq▸ja) ib ▸ sa)).elim
  · exact ji
  · exact (nb (zhu_split_history_mono Z ord his jη ij ib ja s sa)).elim

theorem zhu_split_rank_failure {T G U η F s i:M.Domain}
    (st:M.mem s T)(his:ZhuSplitHistory Z T G U η F)
    (remove:ZhuSplitRemove η U F s i):
    ∃j A,M.mem j i∧Rd_entry_d j A F∧M.mem s A∧
      ¬∃u,M.mem u A∧∃v,M.mem v A∧ZhuSplit G s u v:=by
  obtain ⟨B,_,ib,nb⟩:=remove.2.1
  have miss:=fun h=>nb ((his.2 i remove.1 B ib s).mpr ⟨st,h⟩)
  apply Classical.byContradiction
  intro no
  apply miss
  intro j ji A ja
  have sa:=remove.2.2 j ji A (his.1.output_mem_of_pairMember ja) ja
  refine ⟨sa,?_⟩
  apply Classical.byContradiction
  intro bad
  exact no ⟨j,A,ji,ja,sa,bad⟩

theorem zhu_split_rank_mono {T G U η F s t i j:M.Domain}
    (ord:M.IsOrdinal η)(his:ZhuSplitHistory Z T G U η F)
    (ss:M.mem s T)(_prefix:M.MemberSubset s t)
    (sm:∀u v,ZhuSplit G t u v→ZhuSplit G s u v)
    (sr:ZhuSplitRemove η U F s i)(tr:ZhuSplitRemove η U F t j):
    M.MemberSubset j i:=by
  rcases KP.ordinal_trichotomy_l K (ord.mem tr.1) (ord.mem sr.1) with eq|lt|gt
  · exact eq▸fun _ h=>h
  · exact (ord.mem sr.1).transitive.memberSubset lt
  · obtain ⟨k,A,ki,ka,_,fail⟩:=zhu_split_rank_failure Z ss his sr
    obtain ⟨B,_,ib⟩:=his.1.2.2 i sr.1
    have tb: M.mem t B:=(zhu_split_rank_row Z ord his tr ib).mpr gt
    obtain ⟨_,u,ua,v,va,split⟩:=((his.2 i sr.1 B ib t).mp tb).2 k ki A ka
    exact (fail ⟨u,ua,v,va,sm u v split⟩).elim

include Z in
theorem zhu_split_actual_removal (T G:M.Domain)
    (no:∀C:M.Domain,M.MemberSubset C T→
      (∀s,M.mem s C→∃u,M.mem u C∧∃v,M.mem v C∧ZhuSplit G s u v)→
      ∀s,¬M.mem s C):
    ∃U η F k,M.IsOrdinal η∧ZhuSplitHistory Z T G U η F∧
      M.IsSetFunctionFromTo J k T η∧∀s i,Rd_entry_d s i k→ZhuSplitRemove η U F s i:=by
  obtain ⟨U,η,F,i,j,C,oη,his,_,_,_,_,jc,cs,split⟩:=zhu_split_repeat Z T G
  obtain ⟨k,kf,read⟩:=zhu_split_removal_rank Z oη his jc (no C cs split)
  exact ⟨U,η,F,k,oη,his,kf,read⟩

#print axioms zhu_split_removal_rank
#print axioms zhu_split_rank_row
#print axioms zhu_split_rank_failure
#print axioms zhu_split_rank_mono
#print axioms zhu_split_actual_removal
end UltimateL.RouteCol
