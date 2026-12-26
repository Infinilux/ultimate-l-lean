import ColumnZhuGoodNestedSource
import ColumnFixedShoTreeDown
import ColumnZhuGlobalCertRankImage
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker
open UltimateL.HODSeat.RelativeDegree.Vopenka
variable {N M:Structure.{0}}(W:N.Models ZF)(Z:M.Models ZF)(e:FullMap N M)
local_alias "K" => ZF.modelsKP W
local_alias "I" => kp_pair_l K
local_alias "K'" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K'
set_option maxHeartbeats 5000000

set_predicate ZhuFixedTracks / zhuFixedTracks_m (b y r cr) in N :=
  ⟪(∀i a v q,rd_entry0_sat_l(i,a,b)→kpair0_sat_l(a,v,q)→rd_entry0_sat_l(i,v,y))∧
    ∀i a v,rd_entry0_sat_l(i,a,b)→rd_entry0_sat_l(a,v,cr)→rd_entry0_sat_l(i,v,r)⟫

theorem zhu_fixed_tracks_sub {b b' y r cr:N.Domain}
    (sub:N.MemberSubset b b')(h:ZhuFixedTracks (N:=N) b' y r cr):ZhuFixedTracks (N:=N) b y r cr:=by
  have lift i a (ia:Rd_entry_d i a b):Rd_entry_d i a b':=by
    obtain ⟨p,pa,pb⟩:=ia;exact ⟨p,pa,sub p pb⟩
  exact ⟨fun i a v q ia av=>h.1 i a v q (lift i a ia) av,
    fun i a v ia av=>h.2 i a v (lift i a ia) av⟩

include W Z in
theorem zhu_fixed_tracks_image {b y r cr:N.Domain}:
    ZhuFixedTracks (N:=N) b y r cr↔ZhuFixedTracks (N:=M) (e.map b) (e.map y) (e.map r) (e.map cr):=by
  let ent:= image_entry_iff_l e.map e.inj e.full (KP.exists_pair K) Z.1
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · intro i a v q ia av
      obtain ⟨i₀,a₀,ia₀,rfl,rfl⟩:=image_entry_pull_l K Z.1 e.map e.inj e.full ia
      obtain ⟨v₀,q₀,av₀,rfl,rfl⟩:=image_kpair_pull_l K Z.1 e.map e.inj e.full av
      exact (ent i₀ v₀ y).mp (h.1 i₀ a₀ v₀ q₀ ia₀ av₀)
    · intro i a v ia av
      obtain ⟨i₀,a₀,ia₀,rfl,rfl⟩:=image_entry_pull_l K Z.1 e.map e.inj e.full ia
      obtain ⟨a₁,v₀,av₀,ea,rfl⟩:=image_entry_pull_l K Z.1 e.map e.inj e.full av
      obtain rfl:=e.inj ea
      exact (ent i₀ v₀ r).mp (h.2 i₀ a₁ v₀ ia₀ av₀)
  · intro h
    exact ⟨fun i a v q ia av=>(ent i v y).mpr
      (h.1 _ _ _ _ ((ent i a b).mp ia) (image_kpair_l e.map e.full av)),
      fun i a v ia av=>(ent i v r).mpr (h.2 _ _ _ ((ent i a b).mp ia) ((ent a v cr).mp av))⟩

include W Z in
theorem zhu_two_track_branch_down {w Λ P Q C F T cr cd y r:N.Domain}
    (hw:N.IsOmega w)(dc:Dc_d I w)
    (frame:ZhuGlobalCertFrame W w Λ P Q C cr cd)
    (fs:Fseq_space_d I w C F)(tree:Tree_d F T)
    (yf:N.IsSetFunctionFromTo I y w w)(rf:N.IsSetFunctionFromTo I r w w)
    {d:M.Domain}
    (hit:ZhuGlobalCertAt Z (e.map w) (e.map C) (e.map F) (e.map T) (e.map cr) (e.map cd) (e.map y) (e.map r) d):
    ∃d,ZhuGlobalCertAt W w C F T cr cd y r d:=by
  obtainₛ D,read:=⟪s∈T | ZhuFixedTracks(s,y,r,cr)⟫
  have dt:Tree_d F D:=⟨fun s sd=>tree.1 s ((read s).mp sd).1,
    fun s sd t tf ts=>(read t).mpr ⟨tree.2 s ((read s).mp sd).1 t tf ts,
      zhu_fixed_tracks_sub ts ((read s).mp sd).2⟩⟩
  have across s:M.mem s (e.map D)↔M.mem s (e.map T)∧ZhuFixedTracks (N:=M) s (e.map y) (e.map r) (e.map cr):=by
    constructor
    · intro h
      obtain ⟨s₀,sd,rfl⟩:=(e.full D s).mp h
      exact ⟨e.mem.mpr ((read s₀).mp sd).1,(zhu_fixed_tracks_image W Z e).mp ((read s₀).mp sd).2⟩
    · rintro ⟨st,h⟩
      obtain ⟨s₀,st₀,rfl⟩:=(e.full T s).mp st
      exact e.mem.mpr ((read s₀).mpr ⟨st₀,(zhu_fixed_tracks_image W Z e).mpr h⟩)
  obtain ⟨b,bf,bt,yp,_,_,rp,_⟩:=hit
  have fix:ZhuFixedTracks (N:=M) b (e.map y) (e.map r) (e.map cr):=
    ⟨fun i a v q ia av=>(yp.2 i v).mpr ⟨a,q,ia,av⟩,
      fun i a v ia av=>(rp.2 i v).mpr ⟨a,ia,av⟩⟩
  have bd:Branch_d (e.map F) (e.map D) b:=fun s sf ss=>(across s).mpr ⟨bt s sf ss,zhu_fixed_tracks_sub ss fix⟩
  obtain ⟨b₀,b₀f,b₀d⟩:=fixed_tree_branch_down W Z e hw dc fs dt bf bd
  have bt₀:Branch_d F T b₀:=fun s sf ss=>((read s).mp (b₀d s sf ss)).1
  have fixed:ZhuFixedTracks (N:=N) b₀ y r cr:=by
    have one {i a:N.Domain}(ia:Rd_entry_d i a b₀):
        ∃s,N.mem i w∧N.mem s D∧Rd_entry_d i a s:=by
      have iw:=b₀f.input_mem_of_pairMember ia
      obtain ⟨n,suc,nw⟩:=hw.1.2 i iw
      obtain ⟨s,st,rs⟩:=(tree_branch_l I W hw fs b₀f).mp b₀d n nw
      exact ⟨s,iw,st,(rs.2 i a).mpr ⟨suc.predecessor_mem,ia⟩⟩
    refine ⟨?_,?_⟩
    · intro i a v q ia av
      obtain ⟨s,_,sd,is⟩:=one ia
      exact ((read s).mp sd).2.1 i a v q is av
    · intro i a v ia av
      obtain ⟨s,_,sd,is⟩:=one ia
      exact ((read s).mp sd).2.2 i a v is av
  have lp:N.IsLeftFunctionProjection I y b₀ w w:=by
    refine ⟨yf,fun i v=>⟨?_,?_⟩⟩
    · intro iv
      obtain ⟨a,ac,ia⟩:=b₀f.2.2 i (yf.input_mem_of_pairMember iv)
      obtain ⟨v',_,q,_,av⟩:=(frame.pairC a).mp ac
      obtain rfl:=yf.1.2 i v v' iv (fixed.1 i a v' q ia av)
      exact ⟨a,q,ia,av⟩
    · rintro ⟨a,q,ia,av⟩
      exact fixed.1 i a v q ia av
  have rr:Fseq_recode_d I cr b₀ r:=by
    refine ⟨rf.1.1,fun i v=>⟨?_,?_⟩⟩
    · intro iv
      obtain ⟨a,ac,ia⟩:=b₀f.2.2 i (rf.input_mem_of_pairMember iv)
      obtain ⟨v',_,av⟩:=frame.rFn.2.2 a ac
      obtain rfl:=rf.1.2 i v v' iv (fixed.2 i a v' ia av)
      exact ⟨a,ia,av⟩
    · rintro ⟨a,ia,av⟩
      exact fixed.2 i a v ia av
  obtain ⟨d,df,dd⟩:=ZF.fseq_compose_l I W frame.dFn b₀f
  exact ⟨d,b₀,b₀f,bt₀,lp,rf,df,rr,dd⟩

include W Z in
theorem zhu_global_cert_at_image {w Λ P Q C F T cr cd y r d:N.Domain}
    (frame:ZhuGlobalCertFrame W w Λ P Q C cr cd)
    (cert:ZhuGlobalCertAt W w C F T cr cd y r d):
    ZhuGlobalCertAt Z (e.map w) (e.map C) (e.map F) (e.map T) (e.map cr) (e.map cd) (e.map y) (e.map r) (e.map d):=by
  obtain ⟨b,bf,bt,yp,rf,df,br,bd⟩:=cert
  exact ⟨e.map b,image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K') e.map e.inj e.full bf,
    (vp_literal_branch_image e).mp bt,(vp_literal_left_projection_image W Z e).mp yp,
    image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K') e.map e.inj e.full rf,
    image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K') e.map e.inj e.full df,
    image_fseq_recode_l W Z e.map e.inj e.full frame.rFn bf br,
    image_fseq_recode_l W Z e.map e.inj e.full frame.dFn bf bd⟩

#print axioms zhu_two_track_branch_down
#print axioms zhu_global_cert_at_image
end UltimateL.RouteCol
