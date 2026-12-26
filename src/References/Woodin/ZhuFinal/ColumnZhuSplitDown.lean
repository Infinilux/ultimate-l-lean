import ColumnZhuSplitImage
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.RouteCol.AvgTree
variable {M E:Structure.{0}}(Z:M.Models ZF)(ZE:E.Models ZF)(e:FullMap M E)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "KE" => ZF.modelsKP ZE
local_alias "JE" => kp_pair_l KE
set_option maxHeartbeats 3500000

include Z ZE in
theorem zhu_split_no_safe_down {T G:M.Domain}
    (no:∀C:E.Domain,E.MemberSubset C (e.map T)→
      (∀s,E.mem s C→∃u,E.mem u C∧∃v,E.mem v C∧ZhuSplit (e.map G) s u v)→
      ∀s,¬E.mem s C):∀C:M.Domain,M.MemberSubset C T→
      (∀s,M.mem s C→∃u,M.mem u C∧∃v,M.mem v C∧ZhuSplit G s u v)→
      ∀s,¬M.mem s C:=by
  intro C sub safe s sc
  apply no (e.map C) ((image_subset_iff_l e.map e.inj e.full).mpr sub) ?_ (e.map s) (e.mem.mpr sc)
  intro x xc
  obtain ⟨x₀,xc₀,rfl⟩:=(e.full C x).mp xc
  obtain ⟨u,uc,v,vc,spl⟩:=safe x₀ xc₀
  exact ⟨e.map u,e.mem.mpr uc,e.map v,e.mem.mpr vc,(zhu_split_image Z ZE e ..).mp spl⟩

include Z in
theorem zhu_split_grow_mono {T G U η F k s t i j:M.Domain}
    (graph:∀s u v,ZhuSplit G s u v↔M.mem s T∧M.mem u T∧M.mem v T∧ZhuGrowSplit s u v)
    (ord:M.IsOrdinal η)(his:ZhuSplitHistory Z T G U η F)
    (rk:∀s i,Rd_entry_d s i k→ZhuSplitRemove η U F s i)
    (ss:M.mem s T)(sub:M.MemberSubset s t)(si:Rd_entry_d s i k)(tj:Rd_entry_d t j k):
    M.MemberSubset j i:=by
  exact zhu_split_rank_mono Z ord his ss sub
    (fun u v h=>let q:=(graph t u v).mp h; (graph s u v).mpr ⟨ss,q.2.1,q.2.2.1,zhu_grow_split_prefix sub q.2.2.2⟩)
    (rk s i si) (rk t j tj)

include Z in
theorem zhu_split_row_tree {F T G U η H k j A:M.Domain}
    (tree:Tree_d F T)
    (graph:∀s u v,ZhuSplit G s u v↔M.mem s T∧M.mem u T∧M.mem v T∧ZhuGrowSplit s u v)
    (ord:M.IsOrdinal η)(his:ZhuSplitHistory Z T G U η H)
    (kf:M.IsSetFunctionFromTo J k T η)
    (rk:∀s i,Rd_entry_d s i k→ZhuSplitRemove η U H s i)(ja:Rd_entry_d j A H):
    Tree_d F A:=by
  have sub s sa:=((his.2 j (his.1.input_mem_of_pairMember ja) A ja s).mp sa).1
  refine ⟨fun s sa=>tree.1 s (sub s sa),?_⟩
  intro t ta s sf st
  have tt:=sub t ta
  have ss:=tree.2 t tt s sf st
  obtain ⟨i,_,si⟩:=kf.2.2 s ss
  obtain ⟨l,_,tl⟩:=kf.2.2 t tt
  have le:=zhu_split_grow_mono Z graph ord his rk ss st si tl
  exact (zhu_split_rank_row Z ord his (rk s i si) ja).mpr
    (le j ((zhu_split_rank_row Z ord his (rk t l tl) ja).mp ta))

#print axioms zhu_split_no_safe_down
#print axioms zhu_split_grow_mono
#print axioms zhu_split_row_tree
end UltimateL.RouteCol
