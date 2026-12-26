import ColumnZhuBadGuardImage
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker
variable {M E:Structure.{0}}(Z:M.Models ZF)(ZE:E.Models ZF)(j:FullMap M E)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "KE" => ZF.modelsKP ZE
local_alias "JE" => kp_pair_l KE
local_alias "ent" => image_entry_iff_l j.map j.inj j.full (KP.exists_pair K) ZE.1
local_alias "prodImage" => image_product_l (hEN:=ZE.1) (hPN:=KP.exists_pair KE) j.map j.inj j.full
local_alias "fnImage" => image_function_l (hEN:=ZE.1) (hPN:=KP.exists_pair KE) j.map j.inj j.full
set_option maxHeartbeats 4500000

theorem zhu_bad_letter_read_image {v a b f g m:M.Domain}
    (r:ZhuBadLetterRead v a b f g m):
    ZhuBadLetterRead (j.map v) (j.map a) (j.map b) (j.map f) (j.map g) (j.map m):=by
  obtain ⟨y,k,p,h,u,t,q,vk,kh,pt,hq,qm,au,bt⟩:=r
  exact ⟨j.map y,j.map k,j.map p,j.map h,j.map u,j.map t,j.map q,
    image_kpair_l j.map j.full vk,image_kpair_l j.map j.full kh,image_kpair_l j.map j.full pt,
    image_kpair_l j.map j.full hq,image_kpair_l j.map j.full qm,image_kpair_l j.map j.full au,image_kpair_l j.map j.full bt⟩

include Z ZE in
theorem zhu_bad_letter_frame_image {w Q C P G H A Y l r f g m:M.Domain}
    (frame:ZhuBadLetterFrame Z w Q C P G H A Y l r f g m):
    ZhuBadLetterFrame ZE (j.map w) (j.map Q) (j.map C) (j.map P) (j.map G) (j.map H)
      (j.map A) (j.map Y) (j.map l) (j.map r) (j.map f) (j.map g) (j.map m):=by
  refine ⟨⟨prodImage frame.space.source,prodImage frame.space.payload,prodImage frame.space.gm,
    prodImage frame.space.fgm,prodImage frame.space.alphabetAux,prodImage frame.space.alphabet⟩,
    fnImage frame.lFn,fnImage frame.rFn,fnImage frame.fFn,fnImage frame.gFn,fnImage frame.mFn,?_⟩
  intro v a b i k n vy
  obtain ⟨v₀,vy₀,rfl⟩:=(j.full Y v).mp vy
  obtain ⟨a₀,aC,va₀⟩:=frame.lFn.2.2 v₀ vy₀
  obtain ⟨b₀,bC,vb₀⟩:=frame.rFn.2.2 v₀ vy₀
  obtain ⟨i₀,iw,vi₀⟩:=frame.fFn.2.2 v₀ vy₀
  obtain ⟨k₀,kw,vk₀⟩:=frame.gFn.2.2 v₀ vy₀
  obtain ⟨n₀,nw,vn₀⟩:=frame.mFn.2.2 v₀ vy₀
  have va:Rd_entry_d (j.map v₀) (j.map a₀) (j.map l):=(ent v₀ a₀ l).mp va₀
  have vb:Rd_entry_d (j.map v₀) (j.map b₀) (j.map r):=(ent v₀ b₀ r).mp vb₀
  have vi:Rd_entry_d (j.map v₀) (j.map i₀) (j.map f):=(ent v₀ i₀ f).mp vi₀
  have vk:Rd_entry_d (j.map v₀) (j.map k₀) (j.map g):=(ent v₀ k₀ g).mp vk₀
  have vn:Rd_entry_d (j.map v₀) (j.map n₀) (j.map m):=(ent v₀ n₀ m).mp vn₀
  have read:=zhu_bad_letter_read_image j ((frame.read v₀ a₀ b₀ i₀ k₀ n₀ vy₀).mp ⟨va₀,vb₀,vi₀,vk₀,vn₀⟩)
  constructor
  · rintro ⟨va',vb',vi',vk',vn'⟩
    have ae: j.map a₀=a:=(fnImage frame.lFn).1.2 (j.map v₀) _ _ va va'
    have be: j.map b₀=b:=(fnImage frame.rFn).1.2 (j.map v₀) _ _ vb vb'
    have ie: j.map i₀=i:=(fnImage frame.fFn).1.2 (j.map v₀) _ _ vi vi'
    have ke: j.map k₀=k:=(fnImage frame.gFn).1.2 (j.map v₀) _ _ vk vk'
    have ne: j.map n₀=n:=(fnImage frame.mFn).1.2 (j.map v₀) _ _ vn vn'
    exact ae▸be▸ie▸ke▸ne▸read
  · intro other
    obtain ⟨ae,be,ie,ke,ne⟩:=zhu_bad_letter_unique ZE read other
    exact ⟨ae▸va,be▸vb,ie▸vi,ke▸vk,ne▸vn⟩

include Z ZE in
theorem zhu_global_cert_frame_image {w Λ P Q C rmap dmap:M.Domain}
    (frame:ZhuGlobalCertFrame Z w Λ P Q C rmap dmap):
    ZhuGlobalCertFrame ZE (j.map w) (j.map Λ) (j.map P) (j.map Q) (j.map C) (j.map rmap) (j.map dmap):=by
  have uniqueR {v r r':E.Domain}(h:ZhuGlobalCertR v r)(k:ZhuGlobalCertR v r'):r=r':=by
    obtain ⟨y,q,p,vq,qp⟩:=h
    obtain ⟨y',q',p',vq',qp'⟩:=k
    obtain ⟨rfl,rfl⟩:=kpair_injective_l E vq vq'
    exact (kpair_injective_l E qp qp').1
  have uniqueD {v d d':E.Domain}(h:ZhuGlobalCertD v d)(k:ZhuGlobalCertD v d'):d=d':=by
    obtain ⟨y,q,r,p,l,vq,qp,dl⟩:=h
    obtain ⟨y',q',r',p',l',vq',qp',dl'⟩:=k
    obtain ⟨rfl,rfl⟩:=kpair_injective_l E vq vq'
    obtain ⟨rfl,rfl⟩:=kpair_injective_l E qp qp'
    exact (kpair_injective_l E dl dl').1
  have rImage {v r:M.Domain}(h:ZhuGlobalCertR v r):ZhuGlobalCertR (j.map v) (j.map r):=by
    obtain ⟨y,q,p,vq,qp⟩:=h
    exact ⟨j.map y,j.map q,j.map p,image_kpair_l j.map j.full vq,image_kpair_l j.map j.full qp⟩
  have dImage {v d:M.Domain}(h:ZhuGlobalCertD v d):ZhuGlobalCertD (j.map v) (j.map d):=by
    obtain ⟨y,q,r,p,l,vq,qp,dl⟩:=h
    exact ⟨j.map y,j.map q,j.map r,j.map p,j.map l,image_kpair_l j.map j.full vq,
      image_kpair_l j.map j.full qp,image_kpair_l j.map j.full dl⟩
  refine ⟨prodImage frame.pairP,prodImage frame.pairQ,prodImage frame.pairC,fnImage frame.rFn,fnImage frame.dFn,?_,?_⟩
  · intro v r
    constructor
    · intro vr
      obtain ⟨v₀,r₀,vr₀,rfl,rfl⟩:=image_entry_pull_l K ZE.1 j.map j.inj j.full vr
      obtain ⟨vc,rd⟩:=(frame.rRead v₀ r₀).mp vr₀
      exact ⟨j.mem.mpr vc,rImage rd⟩
    · rintro ⟨vc,rd⟩
      obtain ⟨v₀,vc₀,rfl⟩:=(j.full C v).mp vc
      obtain ⟨r₀,rw,vr₀⟩:=frame.rFn.2.2 v₀ vc₀
      exact uniqueR (rImage ((frame.rRead v₀ r₀).mp vr₀).2) rd▸(ent v₀ r₀ rmap).mp vr₀
  · intro v d
    constructor
    · intro vd
      obtain ⟨v₀,d₀,vd₀,rfl,rfl⟩:=image_entry_pull_l K ZE.1 j.map j.inj j.full vd
      obtain ⟨vc,rd⟩:=(frame.dRead v₀ d₀).mp vd₀
      exact ⟨j.mem.mpr vc,dImage rd⟩
    · rintro ⟨vc,rd⟩
      obtain ⟨v₀,vc₀,rfl⟩:=(j.full C v).mp vc
      obtain ⟨d₀,dw,vd₀⟩:=frame.dFn.2.2 v₀ vc₀
      exact uniqueD (dImage ((frame.dRead v₀ d₀).mp vd₀).2) rd▸(ent v₀ d₀ dmap).mp vd₀

#print axioms zhu_bad_letter_frame_image
#print axioms zhu_global_cert_frame_image
end UltimateL.RouteCol
