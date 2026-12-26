import ColumnZhuDiagramImage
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

include Z ZE in
theorem zhu_rank_track_frame_image {w Λ P Q β A Y drop hmap dmap:M.Domain}
    (frame:ZhuRankTrackFrame Z w Λ P Q β A Y drop hmap dmap):
    ZhuRankTrackFrame ZE (e.map w) (e.map Λ) (e.map P) (e.map Q) (e.map β)
      (e.map A) (e.map Y) (e.map drop) (e.map hmap) (e.map dmap):=by
  have uniqueDrop {v q q':E.Domain}(p:ZhuTrackDrop v q)(p':ZhuTrackDrop v q'):q=q':=by
    obtain ⟨a,p,k,h,vk,kh,qp⟩:=p
    obtain ⟨a',p',k',h',vk',kh',qp'⟩:=p'
    obtain ⟨rfl,rfl⟩:=kpair_injective_l E vk vk'
    obtain ⟨rfl,rfl⟩:=kpair_injective_l E kh kh'
    exact kpair_unique_l E ZE.1 qp qp'
  have uniqueRank {v h h':E.Domain}(p:ZhuTrackRank v h)(p':ZhuTrackRank v h'):h=h':=by
    obtain ⟨a,p,k,vk,kh⟩:=p
    obtain ⟨a',p',k',vk',kh'⟩:=p'
    obtain ⟨rfl,rfl⟩:=kpair_injective_l E vk vk'
    exact (kpair_injective_l E kh kh').2
  have uniqueDiag {v d d':E.Domain}(p:ZhuTrackDiag v d)(p':ZhuTrackDiag v d'):d=d':=by
    obtain ⟨a,p,l,vp,dl⟩:=p
    obtain ⟨a',p',l',vp',dl'⟩:=p'
    obtain ⟨rfl,rfl⟩:=kpair_injective_l E vp vp'
    exact (kpair_injective_l E dl dl').1
  have dropImage {v q:M.Domain}(p:ZhuTrackDrop v q):ZhuTrackDrop (e.map v) (e.map q):=by
    obtain ⟨a,p,k,h,vk,kh,qp⟩:=p
    exact ⟨e.map a,e.map p,e.map k,e.map h,image_kpair_l e.map e.full vk,
      image_kpair_l e.map e.full kh,image_kpair_l e.map e.full qp⟩
  have rankImage {v h:M.Domain}(p:ZhuTrackRank v h):ZhuTrackRank (e.map v) (e.map h):=by
    obtain ⟨a,p,k,vk,kh⟩:=p
    exact ⟨e.map a,e.map p,e.map k,image_kpair_l e.map e.full vk,image_kpair_l e.map e.full kh⟩
  have diagImage {q d:M.Domain}(p:ZhuTrackDiag q d):ZhuTrackDiag (e.map q) (e.map d):=by
    obtain ⟨a,p,l,qp,dl⟩:=p
    exact ⟨e.map a,e.map p,e.map l,image_kpair_l e.map e.full qp,image_kpair_l e.map e.full dl⟩
  refine ⟨image_product_l (hEN:=ZE.1) (hPN:=KP.exists_pair KE) e.map e.inj e.full frame.pairP,
    image_product_l (hEN:=ZE.1) (hPN:=KP.exists_pair KE) e.map e.inj e.full frame.pairQ,
    image_product_l (hEN:=ZE.1) (hPN:=KP.exists_pair KE) e.map e.inj e.full frame.pairA,
    image_product_l (hEN:=ZE.1) (hPN:=KP.exists_pair KE) e.map e.inj e.full frame.pairY,
    image_function_l (hEN:=ZE.1) (hPN:=KP.exists_pair KE) e.map e.inj e.full frame.dropFn,
    image_function_l (hEN:=ZE.1) (hPN:=KP.exists_pair KE) e.map e.inj e.full frame.rankFn,
    image_function_l (hEN:=ZE.1) (hPN:=KP.exists_pair KE) e.map e.inj e.full frame.diagFn,?_,?_,?_⟩
  · intro v q
    constructor
    · intro vq
      obtain ⟨v₀,q₀,vq₀,rfl,rfl⟩:=image_entry_pull_l K ZE.1 e.map e.inj e.full vq
      obtain ⟨vy,p⟩:=(frame.dropRead v₀ q₀).mp vq₀
      exact ⟨e.mem.mpr vy,dropImage p⟩
    · rintro ⟨vy,p⟩
      obtain ⟨v₀,vy₀,rfl⟩:=(e.full Y v).mp vy
      obtain ⟨q₀,qQ,vq₀⟩:=frame.dropFn.2.2 v₀ vy₀
      have eq:=uniqueDrop (dropImage ((frame.dropRead v₀ q₀).mp vq₀).2) p
      exact eq▸(ent v₀ q₀ drop).mp vq₀
  · intro v h
    constructor
    · intro vh
      obtain ⟨v₀,h₀,vh₀,rfl,rfl⟩:=image_entry_pull_l K ZE.1 e.map e.inj e.full vh
      obtain ⟨vy,p⟩:=(frame.rankRead v₀ h₀).mp vh₀
      exact ⟨e.mem.mpr vy,rankImage p⟩
    · rintro ⟨vy,p⟩
      obtain ⟨v₀,vy₀,rfl⟩:=(e.full Y v).mp vy
      obtain ⟨h₀,hβ,vh₀⟩:=frame.rankFn.2.2 v₀ vy₀
      have eq:=uniqueRank (rankImage ((frame.rankRead v₀ h₀).mp vh₀).2) p
      exact eq▸(ent v₀ h₀ hmap).mp vh₀
  · intro q d
    constructor
    · intro qd
      obtain ⟨q₀,d₀,qd₀,rfl,rfl⟩:=image_entry_pull_l K ZE.1 e.map e.inj e.full qd
      obtain ⟨qQ,p⟩:=(frame.diagRead q₀ d₀).mp qd₀
      exact ⟨e.mem.mpr qQ,diagImage p⟩
    · rintro ⟨qQ,p⟩
      obtain ⟨q₀,qQ₀,rfl⟩:=(e.full Q q).mp qQ
      obtain ⟨d₀,dw,qd₀⟩:=frame.diagFn.2.2 q₀ qQ₀
      have eq:=uniqueDiag (diagImage ((frame.diagRead q₀ d₀).mp qd₀).2) p
      exact eq▸(ent q₀ d₀ dmap).mp qd₀

#print axioms zhu_rank_track_frame_image
end UltimateL.RouteCol
