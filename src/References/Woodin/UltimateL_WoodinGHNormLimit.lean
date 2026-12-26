import UltimateL_WoodinGHNormLocalChart
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R θ f g z A S β T F P Ω : M.Domain}
variable (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (th : Theta J R θ) (idx : Kc_index_d J w f g)

variable {B C D H U V L G N κ η p q x y : M.Domain}

/- The canonical evaluator at a nonzero limit is the directed union
of bounded evaluators. All quantification here is over the model,
including the syntax and the level bounds. -/

include Z in
theorem gh_rank_labels_directed {i j : M.Domain}
    (ord : M.IsOrdinal β) (ib : M.mem i β) (jb : M.mem j β)
    (il : GhRankLabels (M:=M) w R z f g S F N i L)
    (jg : GhRankLabels (M:=M) w R z f g S F N j G) :
    ∃ k, M.mem k β ∧ ∃ T, GhRankLabels (M:=M) w R z f g S F N k T ∧
      GhFlatSub (M:=M) L T ∧ GhFlatSub (M:=M) G T := by
  rcases KP.ordinal_trichotomy_l K (ord.mem ib) (ord.mem jb) with rfl|ij|ji
  · exact ⟨i,ib,L,il,fun _ _ => id,gh_rank_label_sub (fun _ => id) jg il⟩
  · exact ⟨j,jb,G,jg,gh_rank_label_sub ((ord.mem jb).transitive _ ij) il jg,fun _ _ => id⟩
  · exact ⟨i,ib,L,il,fun _ _ => id,gh_rank_label_sub ((ord.mem ib).transitive _ ji) jg il⟩

include Z in
set_option maxHeartbeats 2100000 in
theorem gh_rank_hits_at_limit (lim : M.IsLimitOrdinal β)
    (all : ∀ b, M.mem b β → ∃ G, GhRankLabels (M:=M) w R z f g S F N b G)
    (labels : GhRankLabels (M:=M) w R z f g S F N β L) :
    GhFlatHit (M:=M) w R z f g C L z C p x ↔ ∃ b, M.mem b β ∧ ∃ G,
      GhRankLabels (M:=M) w R z f g S F N b G ∧ GhFlatHit (M:=M) w R z f g C G z C p x := by
  refine ⟨fun hit => ?_,fun ⟨b,bo,_,bg,bh⟩ =>
    gh_flat_hit_with_labels (gh_rank_label_sub (lim.1.transitive b bo) bg labels) bh⟩
  obtainₛ V,vr := ⟪R ∪ C⟫
  obtainₛ Q,_rel,qr := ⟪a,y ∈ V | ∃ b ∈ β, ∃ G, GhRankLabels(w,R,z,f,g,S,F,N,b,G) ∧
    GhFlatHit(w,R,z,f,g,C,G,z,C,a,y)⟫ using J
  have cl : GhFlatClosed (M:=M) w R z f g C L z C Q := by
    intro a ar y yc s
    refine (qr _ _).mpr ⟨(vr _).mpr (.inl ar),(vr _).mpr (.inr yc),?_⟩
    obtain ⟨i,iw,t,tr,tag,body⟩ := s
    rcases body with ⟨n,ty⟩|unused|⟨k,km,kn,r,rr,u,ur,b,br,c,cr,ru,bc,v,h,d,rv,bh,cd,op⟩
    · have f : ∃ j, M.mem j β ∧ ∃ G, GhRankLabels (M:=M) w R z f g S F N j G ∧ Rd_entry_d t y G := by
        obtain ⟨tr',e,ew,q,qr',rt,seed|⟨one,m,mb,qm,my⟩⟩ := (labels _ _).mp ty
        · obtain ⟨j,jb⟩ := lim.2.1
          obtain ⟨G,gg⟩ := all j jb
          exact ⟨j,jb,G,gg,(gg _ _).mpr ⟨tr',e,ew,q,qr',rt,.inl seed⟩⟩
        · obtain ⟨j,jb,mj⟩ := lim.2.2 _ mb
          obtain ⟨G,gg⟩ := all j jb
          exact ⟨j,jb,G,gg,(gg _ _).mpr ⟨tr',e,ew,q,qr',rt,.inr ⟨one,m,mj,qm,my⟩⟩⟩
      obtain ⟨j,jb,G,gg,ty'⟩ := f
      exact ⟨j,jb,G,gg,ar,yc,fun W cl => cl a ar y yc ⟨i,iw,t,tr,tag,.inl ⟨n,ty'⟩⟩⟩
    · obtain ⟨j,jb⟩ := lim.2.1
      obtain ⟨G,gg⟩ := all j jb
      exact ⟨j,jb,G,gg,ar,yc,fun W cl => cl a ar y yc ⟨i,iw,t,tr,tag,.inr (.inl unused)⟩⟩
    · obtain ⟨l,lo,X,lx,hx⟩ := ((qr _ _).mp rv).2.2
      obtain ⟨m,mo,Y,my,hy⟩ := ((qr _ _).mp bh).2.2
      obtain ⟨j,jo,T,jt,ht⟩ := ((qr _ _).mp cd).2.2
      obtain ⟨s,so,A,sa,xa,ya⟩ := gh_rank_labels_directed Z lim.1 lo mo lx my
      obtain ⟨o,oo,G,og,ag,tg⟩ := gh_rank_labels_directed Z lim.1 so jo sa jt
      have hx' := gh_flat_hit_with_labels ag (gh_flat_hit_with_labels xa hx)
      have hy' := gh_flat_hit_with_labels ag (gh_flat_hit_with_labels ya hy)
      have ht' := gh_flat_hit_with_labels tg ht
      exact ⟨o,oo,G,og,ar,yc,fun W cl => cl a ar y yc ⟨i,iw,t,tr,tag,.inr (.inr
        ⟨k,km,kn,r,rr,u,ur,b,br,c,cr,ru,bc,v,h,d,hx'.2.2 W cl,hy'.2.2 W cl,ht'.2.2 W cl,op⟩)⟩⟩
  exact ((qr p x).mp (hit.2.2 Q cl)).2.2

include Z in
theorem gh_rank_comparison_at_limit (lim : M.IsLimitOrdinal β)
    (all : ∀ b, M.mem b β → ∃ G, GhRankLabels (M:=M) w R z f g S F N b G)
    (labels : GhRankLabels (M:=M) w R z f g S F N β L) :
    GhFlatCompare (M:=M) w R z f g C L z C p q ↔ ∃ b, M.mem b β ∧ ∃ G,
      GhRankLabels (M:=M) w R z f g S F N b G ∧ GhFlatCompare (M:=M) w R z f g C G z C p q := by
  constructor
  · rintro ⟨x,y,px,qy,r⟩
    obtain ⟨i,ib,G,ig,h⟩ := (gh_rank_hits_at_limit Z lim all labels).mp px
    obtain ⟨j,jb,H,jh,k⟩ := (gh_rank_hits_at_limit Z lim all labels).mp qy
    obtain ⟨m,mb,T,mt,gt,ht⟩ := gh_rank_labels_directed Z lim.1 ib jb ig jh
    exact ⟨m,mb,T,mt,x,y,gh_flat_hit_with_labels gt h,gh_flat_hit_with_labels ht k,r⟩
  · rintro ⟨b,bb,G,bg,x,y,px,qy,r⟩
    have sub := gh_rank_label_sub (lim.1.transitive _ bb) bg labels
    exact ⟨x,y,gh_flat_hit_with_labels sub px,gh_flat_hit_with_labels sub qy,r⟩

#print axioms gh_rank_hits_at_limit
#print axioms gh_rank_comparison_at_limit
end UltimateL.Intro.RankMarker
