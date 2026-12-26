import ColumnZhuSplitUnique
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.RouteCol.AvgTree
open UltimateL.HODSeat.RelativeDegree.Vopenka
variable {M E:Structure.{0}} (Z:M.Models ZF)(ZE:E.Models ZF)(e:FullMap M E)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "KE" => ZF.modelsKP ZE
local_alias "JE" => kp_pair_l KE
local_alias "ent" => image_entry_iff_l e.map e.inj e.full (KP.exists_pair K) ZE.1
set_option maxHeartbeats 4500000

include Z ZE in
/-- A true ordinal tree whose REAL projection is enumerably covered in
a full-member outer model cannot gain projected reals there. The
ordinal witness branches themselves may be new. No covering theorem
for arbitrary branches, or countability of the tree, is used. -/
theorem zhu_counted_projection_down {w α Q F T:M.Domain}{R Elist:E.Domain}
    (hw:M.IsOmega w)(oa:M.IsOrdinal α)(pair:M.IsCartesianProduct J Q w α)
    (fs:Fseq_space_d J w Q F)(tree:Tree_d F T)
    (real:Baire_d JE (e.map w) R)(dc:Dc_d JE (e.map w))
    (en:E.IsSetFunctionFromTo JE Elist (e.map w) R)
    (cover:∀b x,E.IsSetFunctionFromTo JE b (e.map w) (e.map Q)→Branch_d (e.map F) (e.map T) b→
      E.IsLeftFunctionProjection JE x b (e.map w) (e.map w)→∃i,Rd_entry_d i x Elist)
    {b x:E.Domain}(bf:E.IsSetFunctionFromTo JE b (e.map w) (e.map Q))
    (bt:Branch_d (e.map F) (e.map T) b)(xp:E.IsLeftFunctionProjection JE x b (e.map w) (e.map w)):
    ∃y c,e.map y=x∧M.IsSetFunctionFromTo J c w Q∧Branch_d F T c∧
      M.IsLeftFunctionProjection J y c w w:=by
  have he:=real.1
  have pairE:=image_product_l (hEN:=ZE.1) (hPN:=KP.exists_pair KE) e.map e.inj e.full pair
  have fsE:=image_fseq_l Z ZE e.map e.inj e.full hw he fs
  have treeImage {V:M.Domain}(tv:Tree_d F V):Tree_d (e.map F) (e.map V):=by
    refine ⟨fun s sv=>?_,?_⟩
    · obtain ⟨s₀,sv₀,rfl⟩:=(e.full V s).mp sv
      exact e.mem.mpr (tv.1 s₀ sv₀)
    · intro t tt s sf st
      obtain ⟨t₀,tt₀,rfl⟩:=(e.full V t).mp tt
      obtain ⟨s₀,sf₀,rfl⟩:=(e.full F s).mp sf
      exact e.mem.mpr (tv.2 t₀ tt₀ s₀ sf₀ ((image_subset_iff_l e.map e.inj e.full).mp st))
  have treeE:=treeImage tree
  obtain ⟨G,graph⟩:=zhu_split_graph Z T
  have graphE:=zhu_split_graph_image Z ZE e graph
  have noE C sub safe:=zhu_split_no_safe ZE real dc pairE fsE treeE graphE en cover (C:=C) sub safe
  obtain ⟨U,η,H,k,ord,his,kf,rk⟩:=zhu_split_actual_removal Z T G
    (zhu_split_no_safe_down Z ZE e noE)
  have ordE: E.IsOrdinal (e.map η):=(KP.kp_ord_image_l K KE e.map e.inj e.full).mp ord
  have kfE:=image_function_l (hEN:=ZE.1) (hPN:=KP.exists_pair KE) e.map e.inj e.full kf
  -- Minimize in the actual outer ordinal the rank of a finite prefix.
  let etaE:=e.map η
  let TE:=e.map T
  let kE:=e.map k
  obtainₛ V,vr:=⟪i∈etaE | ∃s∈TE,s⊆b∧rd_entry0_sat_l(s,i,kE)⟫ using JE
  have neV:∃i,E.mem i V:=by
    obtain ⟨o,_,ow⟩:=he.1.1
    obtain ⟨s,sf,rs,_⟩:=ds_prefix_l JE ZE he bf ow
    have sb: E.MemberSubset s b:=(ds_restrict_iff_l JE sf bf.1).mp rs
    have st:=bt s ((fsE s).mpr ⟨o,ow,sf⟩) sb
    obtain ⟨i,iη,si⟩:=kfE.2.2 s st
    exact ⟨i,(vr i).mpr ⟨iη,s,st,sb,si⟩⟩
  obtain ⟨i,iv,min⟩:=KP.mem_minimal_exists_d KE neV
  obtain ⟨iη,s,st,sb,si⟩:=(vr i).mp iv
  obtain ⟨s₀,st₀,rfl⟩:=(e.full T s).mp st
  obtain ⟨i₀,iη₀,rfl⟩:=(e.full η i).mp iη
  have si₀:Rd_entry_d s₀ i₀ k:=(ent s₀ i₀ k).mpr si
  obtain ⟨j,A,ji,ja,sa,fail⟩:=zhu_split_rank_failure Z st₀ his (rk s₀ i₀ si₀)
  have row:=zhu_split_row_tree Z tree graph ord his kf rk ja
  -- All outer prefixes of b are in the literal image of the earlier
  -- live row. No range of an ordinal branch is assumed to be old.
  have bA:Branch_d (e.map F) (e.map A) b:=by
    intro t tf tb
    have tt:=bt t tf tb
    obtain ⟨t₀,tt₀,rfl⟩:=(e.full T t).mp tt
    obtain ⟨l,lη,tl⟩:=kf.2.2 t₀ tt₀
    have tlE:Rd_entry_d (e.map t₀) (e.map l) (e.map k):=(ent t₀ l k).mp tl
    have lv:E.mem (e.map l) V:=(vr _).mpr ⟨e.mem.mpr lη,e.map t₀,tt,tb,tlE⟩
    have jl:M.mem j l:=by
      rcases KP.ordinal_trichotomy_l K (ord.mem iη₀) (ord.mem lη) with eq|il|li
      · exact eq▸ji
      · exact (ord.mem lη).transitive i₀ il j ji
      · exact (min _ lv (e.mem.mpr li)).elim
    exact e.mem.mpr ((zhu_split_rank_row Z ord his (rk t₀ l tl) ja).mpr jl)
  obtain ⟨C,cTree,cr⟩:=zhu_split_cone_tree Z hw fs row (tree.1 s₀ st₀)
  have crE:∀t,E.mem t (e.map C)↔E.mem t (e.map A)∧
      (E.MemberSubset t (e.map s₀)∨E.MemberSubset (e.map s₀) t):=by
    intro t
    constructor
    · intro tc
      obtain ⟨t₀,tc₀,rfl⟩:=(e.full C t).mp tc
      obtain ⟨ta,ts|ts⟩:=(cr t₀).mp tc₀
      · exact ⟨e.mem.mpr ta,.inl ((image_subset_iff_l e.map e.inj e.full).mpr ts)⟩
      · exact ⟨e.mem.mpr ta,.inr ((image_subset_iff_l e.map e.inj e.full).mpr ts)⟩
    · rintro ⟨ta,ts|ts⟩
      · obtain ⟨t₀,ta₀,rfl⟩:=(e.full A t).mp ta
        exact e.mem.mpr ((cr t₀).mpr ⟨ta₀,.inl ((image_subset_iff_l e.map e.inj e.full).mp ts)⟩)
      · obtain ⟨t₀,ta₀,rfl⟩:=(e.full A t).mp ta
        exact e.mem.mpr ((cr t₀).mpr ⟨ta₀,.inr ((image_subset_iff_l e.map e.inj e.full).mp ts)⟩)
  have bC:Branch_d (e.map F) (e.map C) b:=fun t tf tb=>(crE t).mpr
    ⟨bA t tf tb,zhu_prefix_comparable ZE he fsE tf (e.mem.mpr (tree.1 s₀ st₀)) bf.1 tb sb⟩
  -- Ordinal-tree rank reflection supplies an actual lower branch of C.
  have lower:∃c,M.IsSetFunctionFromTo J c w Q∧Branch_d F C c:=by
    apply Classical.byContradiction
    intro no
    obtain ⟨δ,f,r⟩:=zhu_ordinal_tree_rank Z hw oa pair fs cTree
      (fun c cf ct=>no ⟨c,cf,ct⟩)
    exact zhu_ranked_tree_branchless Z ZE e hw fsE (treeImage cTree) r b bf bC
  obtain ⟨c,cf,ct⟩:=lower
  obtain ⟨y,yp⟩:=avg_branch_left_exists Z pair cf
  have cA:Branch_d F A c:=fun t tf tc=>((cr t).mp (ct t tf tc)).1
  have sc:=zhu_cone_branch_through Z hw fs (tree.1 s₀ st₀) cr cf ct
  have cfE:=image_function_l (hEN:=ZE.1) (hPN:=KP.exists_pair KE) e.map e.inj e.full cf
  have cAE:Branch_d (e.map F) (e.map A) (e.map c):=(vp_literal_branch_image e).mp cA
  have ypE:=(vp_literal_left_projection_image Z ZE e).mp yp
  have same:e.map y=x:=by
    apply Classical.byContradiction
    intro ne
    obtain ⟨u,ua,v,va,sp⟩:=zhu_branch_split_witness ZE he fsE (e.mem.mpr (tree.1 s₀ st₀))
      cfE bf cAE bA ((image_subset_iff_l e.map e.inj e.full).mpr sc) sb ypE xp ne
    obtain ⟨u₀,ua₀,rfl⟩:=(e.full A u).mp ua
    obtain ⟨v₀,va₀,rfl⟩:=(e.full A v).mp va
    have ut:=((his.2 j (his.1.input_mem_of_pairMember ja) A ja u₀).mp ua₀).1
    have vt:=((his.2 j (his.1.input_mem_of_pairMember ja) A ja v₀).mp va₀).1
    exact fail ⟨u₀,ua₀,v₀,va₀,(graph s₀ u₀ v₀).mpr
      ⟨st₀,ut,vt,(zhu_grow_split_image Z ZE e ..).mpr sp⟩⟩
  exact ⟨y,c,same,cf,fun t tf tc=>((his.2 j (his.1.input_mem_of_pairMember ja) A ja t).mp
    (cA t tf tc)).1,yp⟩

#print axioms zhu_counted_projection_down
end UltimateL.RouteCol
