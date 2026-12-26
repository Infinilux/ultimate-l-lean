import ColumnZhuRankMaskRead
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker
variable {M E:Structure.{0}}(Z:M.Models ZF)(ZE:E.Models ZF)(e:FullMap M E)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "KE" => ZF.modelsKP ZE
local_alias "JE" => kp_pair_l KE
local_alias "ent" => image_entry_iff_l e.map e.inj e.full (KP.exists_pair K) ZE.1
set_option maxHeartbeats 4000000

include Z in
theorem zhu_same_members_image (a b:M.Domain):
    (∀x,M.mem x a↔M.mem x b)↔(∀x,E.mem x (e.map a)↔E.mem x (e.map b)):=by
  constructor
  · intro h x
    rw [Z.1.eq_of_same_members _ _ h]
  · intro h x
    exact e.mem.symm.trans ((h (e.map x)).trans e.mem)

include Z ZE in
theorem zhu_np_image (P i j k:M.Domain):
    Np_d J P i j k↔Np_d JE (e.map P) (e.map i) (e.map j) (e.map k):=by
  refine ⟨?_,?_⟩
  · rintro ⟨p,pi,pk⟩
    exact ⟨e.map p,image_kpair_l e.map e.full pi,(ent p k P).mp pk⟩
  · rintro ⟨p,pi,pk⟩
    obtain ⟨p₀,k₀,pk₀,rfl,kEq⟩:=image_entry_pull_l K ZE.1 e.map e.inj e.full pk
    exact ⟨p₀,(image_kpair_iff_l K ZE.1 e.map e.inj e.full).mpr pi,(e.inj kEq)▸pk₀⟩

include Z ZE in
theorem zhu_diag_active_image (P one d i:M.Domain):
    ZhuDiagActive Z P one d i↔ZhuDiagActive ZE (e.map P) (e.map one) (e.map d) (e.map i):=by
  constructor
  · rintro ⟨k,ik,ko⟩
    exact ⟨e.map k,(zhu_np_image Z ZE e ..).mp ik,(ent k one d).mp ko⟩
  · rintro ⟨k,ik,ko⟩
    obtain ⟨k₀,o₀,ko₀,rfl,oo⟩:=image_entry_pull_l K ZE.1 e.map e.inj e.full ko
    exact ⟨k₀,(zhu_np_image Z ZE e ..).mpr ik,e.inj oo▸ko₀⟩

include Z ZE in
theorem zhu_diag_edge_image (P one d i j:M.Domain):
    ZhuDiagEdge Z P one d i j↔ZhuDiagEdge ZE (e.map P) (e.map one) (e.map d) (e.map i) (e.map j):=by
  constructor
  · rintro ⟨ne,k,ijk,ko⟩
    exact ⟨fun eq=>ne ((zhu_same_members_image Z e ..).mpr eq),e.map k,
      (zhu_np_image Z ZE e ..).mp ijk,(ent k one d).mp ko⟩
  · rintro ⟨ne,k,ijk,ko⟩
    obtain ⟨k₀,o₀,ko₀,rfl,oo⟩:=image_entry_pull_l K ZE.1 e.map e.inj e.full ko
    exact ⟨fun eq=>ne ((zhu_same_members_image Z e ..).mp eq),k₀,
      (zhu_np_image Z ZE e ..).mpr ijk,e.inj oo▸ko₀⟩

include Z ZE in
theorem zhu_diagram_guard_image (P one d h:M.Domain):
    ZhuDiagramGuard Z P one d h↔ZhuDiagramGuard ZE (e.map P) (e.map one) (e.map d) (e.map h):=by
  constructor
  · intro guard i j u v k c ai aj iu jv ij kc
    obtain ⟨i₀,u₀,iu₀,rfl,rfl⟩:=image_entry_pull_l K ZE.1 e.map e.inj e.full iu
    obtain ⟨j₀,v₀,jv₀,rfl,rfl⟩:=image_entry_pull_l K ZE.1 e.map e.inj e.full jv
    obtain ⟨k₀,c₀,kc₀,rfl,rfl⟩:=image_entry_pull_l K ZE.1 e.map e.inj e.full kc
    obtain ⟨eq,cmp⟩:=guard i₀ j₀ u₀ v₀ k₀ c₀
      ((zhu_diag_active_image Z ZE e ..).mpr ai) ((zhu_diag_active_image Z ZE e ..).mpr aj)
      iu₀ jv₀ ((zhu_np_image Z ZE e ..).mpr ij) kc₀
    refine ⟨(zhu_same_members_image Z e ..).symm.trans (eq.trans (zhu_same_members_image Z e ..)),?_⟩
    intro ne
    exact (zhu_same_members_image Z e ..).symm.trans ((cmp (fun h=>ne ((zhu_same_members_image Z e ..).mp h))).trans e.mem.symm)
  · intro guard i j u v k c ai aj iu jv ij kc
    obtain ⟨eq,cmp⟩:=guard (e.map i) (e.map j) (e.map u) (e.map v) (e.map k) (e.map c)
      ((zhu_diag_active_image Z ZE e ..).mp ai) ((zhu_diag_active_image Z ZE e ..).mp aj)
      ((ent i u h).mp iu) ((ent j v h).mp jv) ((zhu_np_image Z ZE e ..).mp ij) ((ent k c d).mp kc)
    refine ⟨(zhu_same_members_image Z e ..).trans (eq.trans (zhu_same_members_image Z e ..).symm),?_⟩
    intro ne
    exact (zhu_same_members_image Z e ..).trans ((cmp (fun h=>ne ((zhu_same_members_image Z e ..).mpr h))).trans e.mem)

include Z ZE in
theorem zhu_diagram_rank_image {w P one d a:M.Domain}
    (rank:ZhuDiagramRank Z w P one d a):
    ZhuDiagramRank ZE (e.map w) (e.map P) (e.map one) (e.map d) (e.map a):=by
  obtain ⟨oa,D,f,dr,fb,fr⟩:=rank
  have oaE: E.IsOrdinal (e.map a):=(KP.kp_ord_image_l K KE e.map e.inj e.full).mp oa
  have fbE:E.IsSetBijectionFromTo JE (e.map f) (e.map D) (e.map a):=by
    refine ⟨image_injection_l (hEN:=ZE.1) (hPN:=KP.exists_pair KE) e.map e.inj e.full fb.1,?_⟩
    intro i ia
    obtain ⟨i₀,ia₀,rfl⟩:=(e.full a i).mp ia
    obtain ⟨j,jD,ji⟩:=fb.2 i₀ ia₀
    exact ⟨e.map j,e.mem.mpr jD,(ent j i₀ f).mp ji⟩
  refine ⟨oaE,e.map D,e.map f,?_,fbE,?_⟩
  · intro i
    constructor
    · intro id
      obtain ⟨i₀,id₀,rfl⟩:=(e.full D i).mp id
      obtain ⟨iw,ia⟩:=(dr i₀).mp id₀
      exact ⟨e.mem.mpr iw,(zhu_diag_active_image Z ZE e ..).mp ia⟩
    · rintro ⟨iw,ia⟩
      obtain ⟨i₀,iw₀,rfl⟩:=(e.full w i).mp iw
      exact e.mem.mpr ((dr i₀).mpr ⟨iw₀,(zhu_diag_active_image Z ZE e ..).mpr ia⟩)
  · intro i j u v iu jv
    obtain ⟨i₀,u₀,iu₀,rfl,rfl⟩:=image_entry_pull_l K ZE.1 e.map e.inj e.full iu
    obtain ⟨j₀,v₀,jv₀,rfl,rfl⟩:=image_entry_pull_l K ZE.1 e.map e.inj e.full jv
    exact (zhu_diag_edge_image Z ZE e ..).symm.trans ((fr i₀ j₀ u₀ v₀ iu₀ jv₀).trans e.mem.symm)

#print axioms zhu_diagram_guard_image
#print axioms zhu_diagram_rank_image
end UltimateL.RouteCol
