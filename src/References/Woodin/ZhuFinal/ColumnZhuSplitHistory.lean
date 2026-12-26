import UltimateL_WoodinGHJumpSeries
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker
variable {M:Structure.{0}}(Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 3000000

/-- Actual triple relation on tree nodes. G is a set of (s,(u,v)). -/
set_predicate ZhuSplit / zhuSplit_m (G s u v) in M :=
  ⟪∃p∈G,∃q,kpair0_sat_l(p,s,q)∧kpair0_sat_l(q,u,v)⟫

set_predicate ZhuSplitStage / zhuSplitStage_m (T G H A) in M :=
  ⟪∀s,s∈A↔s∈T∧∀i B,rd_entry0_sat_l(i,B,H)→
    (s∈B∧∃u∈B,∃v∈B,ZhuSplit(G,s,u,v))⟫

include Z in
theorem zhu_split_stage_exists (T G H:M.Domain):∃A,ZhuSplitStage T G H A:=by
  obtainₛ A,read:=⟪s∈T|∀i B,rd_entry0_sat_l(i,B,H)→
    (s∈B∧∃u∈B,∃v∈B,ZhuSplit(G,s,u,v))⟫
  exact ⟨A,read⟩

include Z in
theorem zhu_split_stage_unique {T G H A B:M.Domain}
    (a:ZhuSplitStage T G H A)(b:ZhuSplitStage T G H B):A=B:=
  Z.1.eq_of_same_members _ _ (fun s=>(a s).trans (b s).symm)

noncomputable def zhuSplitOp:BinarySchema 2:=⟨closedₛ zhuSplitStage_m (.bound 2) (.bound 3) (.bound 1) .newest⟩

include Z in
theorem zhu_split_op_read (T G H A:M.Domain):
    zhuSplitOp.denote (⟨fun i=>[T,G].get i,fun _=>T⟩:Env M 2) H A↔
    ZhuSplitStage T G H A:=by
  simp only [zhuSplitOp,schema_eval,zhuSplitStage_sat_l Z.1]
  rfl

/-- All live rows up to an actual ordinal; each row intersects the
splitting derivatives of every preceding live row. -/
def ZhuSplitHistory (T G U η F:M.Domain):Prop:=
  M.IsSetFunctionFromTo J F η U∧
  ∀i,M.mem i η→∀A,Rd_entry_d i A F→
    ∀s,M.mem s A↔M.mem s T∧∀j,M.mem j i→∀B,Rd_entry_d j B F→
      M.mem s B∧∃u,M.mem u B∧∃v,M.mem v B∧ZhuSplit G s u v

include Z in
theorem zhu_split_history (T G U η:M.Domain)(pow:M.IsPowerSetOf U T)(ord:M.IsOrdinal η):
    ∃F,ZhuSplitHistory Z T G U η F:=by
  let ρ:Env M 2:=⟨fun i=>[T,G].get i,fun _=>T⟩
  have total:M.IsClassFunctionOnTransfiniteSequences J (zhuSplitOp.denote ρ):=by
    intro H _
    obtain ⟨A,ar⟩:=zhu_split_stage_exists Z T G H
    exact ⟨A,(zhu_split_op_read Z T G H A).mpr ar,fun B br=>
      zhu_split_stage_unique Z ((zhu_split_op_read Z T G H B).mp br) ar⟩
  obtain ⟨F,ff,rec⟩:=ZF.recursiveSequence_exists Z J ρ zhuSplitOp total ord
  have fd:M.IsSetFunctionFromTo J F η U:=⟨ff.2.1,ff.2.2,fun i ih=>by
    obtain ⟨A,ia⟩:=(ff.2.2 i).mp ih
    obtain ⟨H,_,last⟩:=rec i ih A ia
    have stage:ZhuSplitStage T G H A:=(zhu_split_op_read Z T G H A).mp last
    exact ⟨A,(pow A).mpr (fun s sa=>((stage s).mp sa).1),ia⟩⟩
  refine ⟨F,fd,fun i ih A ia s=>?_⟩
  obtain ⟨H,h,st⟩:=rec i ih A ia
  have read:ZhuSplitStage T G H A:=(zhu_split_op_read Z T G H A).mp st
  refine (read s).trans (and_congr_right (fun _=>?_))
  constructor
  · intro all j ji B jb
    exact all j B ((h.2 j B).mpr ⟨ji,jb⟩)
  · intro all j B jb
    obtain ⟨ji,jb'⟩:=(h.2 j B).mp jb
    exact all j ji B jb'

theorem zhu_split_history_mono {T G U η F i j A B:M.Domain}
    (_ord:M.IsOrdinal η)(his:ZhuSplitHistory Z T G U η F)(jh:M.mem j η)(ij:M.mem i j)
    (ia:Rd_entry_d i A F)(jb:Rd_entry_d j B F):M.MemberSubset B A:=by
  intro s sb
  exact (((his.2 j jh B jb s).mp sb).2 i ij A ia).1

include Z in
/-- An actual repeated live row exists before Hartogs(P(T)). Its
nodes each have two designated split successors still in that row. -/
theorem zhu_split_repeat (T G:M.Domain):
    ∃U η F i j C,M.IsOrdinal η∧ZhuSplitHistory Z T G U η F∧
      M.mem i j∧M.mem i η∧M.mem j η∧Rd_entry_d i C F∧Rd_entry_d j C F∧
      M.MemberSubset C T∧∀s,M.mem s C→∃u,M.mem u C∧∃v,M.mem v C∧ZhuSplit G s u v:=by
  obtain ⟨U,pow⟩:=ZF.exists_powerSet Z T
  obtain ⟨η,hh⟩:=ZF.exists_hartogsNumber Z J U
  obtain ⟨F,his⟩:=zhu_split_history Z T G U η pow hh.1
  have notinj:¬M.IsSetInjectionFromTo J F η U:=fun inj=>KP.mem_irrefl_d K η ((hh.2 η hh.1).mpr ⟨F,inj⟩)
  obtain ⟨a,b,C,ac,bc,ne⟩:∃a b C,Rd_entry_d a C F∧Rd_entry_d b C F∧a≠b:=by
    apply Classical.byContradiction
    intro no
    exact notinj ⟨his.1,fun a b C ac bc=>Classical.byContradiction fun ne=>no ⟨a,b,C,ac,bc,ne⟩⟩
  have ah:=his.1.input_mem_of_pairMember ac
  have bh:=his.1.input_mem_of_pairMember bc
  obtain ⟨i,j,ij,ih,jh,ic,jc⟩:∃i j,M.mem i j∧M.mem i η∧M.mem j η∧Rd_entry_d i C F∧Rd_entry_d j C F:=by
    rcases KP.ordinal_trichotomy_l K (hh.1.mem ah) (hh.1.mem bh) with eq|ab|ba
    · exact (ne eq).elim
    · exact ⟨a,b,ab,ah,bh,ac,bc⟩
    · exact ⟨b,a,ba,bh,ah,bc,ac⟩
  exact ⟨U,η,F,i,j,C,hh.1,his,ij,ih,jh,ic,jc,
    fun s sc=>((his.2 j jh C jc s).mp sc).1,
    fun s sc=>(((his.2 j jh C jc s).mp sc).2 i ij C ic).2⟩

#print axioms zhu_split_history
#print axioms zhu_split_history_mono
#print axioms zhu_split_repeat
end UltimateL.RouteCol
