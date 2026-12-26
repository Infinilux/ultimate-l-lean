import ColumnZhuSplitNoSafe
import ColumnZhuBadTreeRank
import YesMetaZFC.Model.Forcing.Ground.CheckPool
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.RouteCol.AvgTree
variable {M E:Structure.{0}} (Z:M.Models ZF)(ZE:E.Models ZF)(e:FullMap M E)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "KE" => ZF.modelsKP ZE
local_alias "JE" => kp_pair_l KE
local_alias "ent" => image_entry_iff_l e.map e.inj e.full (KP.exists_pair K) ZE.1
set_option maxHeartbeats 3500000

include Z ZE in
theorem zhu_real_disagree_image (u v:M.Domain):
    ZhuRealDisagree u v↔ZhuRealDisagree (e.map u) (e.map v):=by
  constructor
  · rintro ⟨i,a,b,c,d,q,r,ia,ib,ac,bd,ne⟩
    exact ⟨e.map i,e.map a,e.map b,e.map c,e.map d,e.map q,e.map r,(ent i a u).mp ia,(ent i b v).mp ib,
      image_kpair_l e.map e.full ac,image_kpair_l e.map e.full bd,fun h=>ne (fun x=>e.mem.symm.trans ((h (e.map x)).trans e.mem))⟩
  · rintro ⟨i,a,b,c,d,q,r,⟨p,pa,pu⟩,⟨p',pb,pv⟩,ac,bd,ne⟩
    obtain ⟨p₀,p₀u,rfl⟩:=(e.full u p).mp pu
    obtain ⟨p₁,p₁v,rfl⟩:=(e.full v p').mp pv
    obtain ⟨i₀,a₀,pa₀,rfl,rfl⟩:=image_kpair_pull_l K ZE.1 e.map e.inj e.full pa
    obtain ⟨i₁,b₀,pb₀,ii,rfl⟩:=image_kpair_pull_l K ZE.1 e.map e.inj e.full pb
    obtain rfl:=e.inj ii
    obtain ⟨c₀,q₀,ac₀,rfl,rfl⟩:=image_kpair_pull_l K ZE.1 e.map e.inj e.full ac
    obtain ⟨d₀,r₀,bd₀,rfl,rfl⟩:=image_kpair_pull_l K ZE.1 e.map e.inj e.full bd
    exact ⟨i₁,a₀,b₀,c₀,d₀,q₀,r₀,⟨p₀,pa₀,p₀u⟩,⟨p₁,pb₀,p₁v⟩,ac₀,bd₀,fun eq=>
      ne (fun x=>by
        have e0:=Z.1.eq_of_same_members _ _ eq
        rw [e0])⟩

include Z ZE in
theorem zhu_split_image (G s u v:M.Domain):
    ZhuSplit G s u v↔ZhuSplit (e.map G) (e.map s) (e.map u) (e.map v):=by
  constructor
  · rintro ⟨p,pg,q,ps,qu⟩
    exact ⟨e.map p,e.mem.mpr pg,e.map q,image_kpair_l e.map e.full ps,image_kpair_l e.map e.full qu⟩
  · rintro ⟨p,pg,q,ps,qu⟩
    obtain ⟨p₀,pg₀,rfl⟩:=(e.full G p).mp pg
    obtain ⟨s₀,q₀,ps₀,se,rfl⟩:=image_kpair_pull_l K ZE.1 e.map e.inj e.full ps
    obtain ⟨u₀,v₀,qu₀,ue,ve⟩:=image_kpair_pull_l K ZE.1 e.map e.inj e.full qu
    obtain rfl:=e.inj se
    obtain rfl:=e.inj ue
    obtain rfl:=e.inj ve
    exact ⟨p₀,pg₀,q₀,ps₀,qu₀⟩

include Z ZE in
theorem zhu_grow_split_image (s u v:M.Domain):
    ZhuGrowSplit s u v↔ZhuGrowSplit (e.map s) (e.map u) (e.map v):=by
  have neq (a b:M.Domain):(¬∀x,M.mem x a↔M.mem x b)↔
      (¬∀x,E.mem x (e.map a)↔E.mem x (e.map b)):=by
    refine ⟨fun ne eq=>ne (fun x=>(e.mem.symm : M.mem x a↔E.mem (e.map x) (e.map a)).trans
      ((eq (e.map x)).trans e.mem)),fun ne eq=>ne (fun x=>by rw [Z.1.eq_of_same_members _ _ eq])⟩
  exact and_congr (image_subset_iff_l e.map e.inj e.full).symm
    (and_congr (image_subset_iff_l e.map e.inj e.full).symm
      (and_congr (neq s u) (and_congr (neq s v) (zhu_real_disagree_image Z ZE e u v))))

include Z ZE in
theorem zhu_split_graph_image {T G:M.Domain}
    (graph:∀s u v,ZhuSplit G s u v↔M.mem s T∧M.mem u T∧M.mem v T∧ZhuGrowSplit s u v):
    ∀s u v,ZhuSplit (e.map G) s u v↔
      E.mem s (e.map T)∧E.mem u (e.map T)∧E.mem v (e.map T)∧ZhuGrowSplit s u v:=by
  -- Every graph triple's components are literal old objects.
  intro s u v
  constructor
  · rintro ⟨p,pg,q,ps,qu⟩
    obtain ⟨p₀,pg₀,rfl⟩:=(e.full G p).mp pg
    obtain ⟨s₀,q₀,ps₀,rfl,rfl⟩:=image_kpair_pull_l K ZE.1 e.map e.inj e.full ps
    obtain ⟨u₀,v₀,qu₀,rfl,rfl⟩:=image_kpair_pull_l K ZE.1 e.map e.inj e.full qu
    obtain ⟨ss,uu,vv,grow⟩:=(graph s₀ u₀ v₀).mp ⟨p₀,pg₀,q₀,ps₀,qu₀⟩
    exact ⟨e.mem.mpr ss,e.mem.mpr uu,e.mem.mpr vv,(zhu_grow_split_image Z ZE e ..).mp grow⟩
  · rintro ⟨ss,uu,vv,grow⟩
    obtain ⟨s₀,ss₀,rfl⟩:=(e.full T s).mp ss
    obtain ⟨u₀,uu₀,rfl⟩:=(e.full T u).mp uu
    obtain ⟨v₀,vv₀,rfl⟩:=(e.full T v).mp vv
    exact (zhu_split_image Z ZE e ..).mp ((graph s₀ u₀ v₀).mpr
      ⟨ss₀,uu₀,vv₀,(zhu_grow_split_image Z ZE e ..).mpr grow⟩)

#print axioms zhu_real_disagree_image
#print axioms zhu_split_image
#print axioms zhu_grow_split_image
#print axioms zhu_split_graph_image
end UltimateL.RouteCol
