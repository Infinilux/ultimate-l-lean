import UltimateL_WoodinIssue30TrueOrdinal
/-!
# Issue 30: the finite-clash fence reflects down a full map

The upper blocking relation may have arbitrary extra edges. We do
not assume it is in the image or try to pull its rank down. We
construct the exact lower bad-step relation, then test the image
of each nonempty lower subset against the given upper relation.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.RankMarker
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)


variable {N : Structure.{0}} (ZN : N.Models ZF) (k : FullMap M N)
include Z ZN

theorem issue30_width_image {n s : M.Domain} (h : Issue30Width (M:=M) n s) :
    Issue30Width (M:=N) (k.map n) (k.map s) := by
  intro i
  constructor
  · intro ni
    obtain ⟨j,nj,rfl⟩ := (k.full n _).mp ni
    obtain ⟨b,jb⟩ := (h j).mp nj
    exact ⟨k.map b,(image_entry_iff_l k.map k.inj k.full
      (KP.exists_pair (ZF.modelsKP Z)) ZN.1 _ _ _).mp jb⟩
  · rintro ⟨b,ib⟩
    obtain ⟨j,c,jc,rfl,rfl⟩ := image_entry_pull_l (ZF.modelsKP Z) ZN.1 k.map k.inj k.full ib
    exact k.mem.mpr ((h j).mpr ⟨c,jc⟩)

theorem issue30_align_image {n a b R T u v : M.Domain}
    (h : Issue30Align (M:=M) n a b R T u v) :
    Issue30Align (M:=N) (k.map n) (k.map a) (k.map b) (k.map R) (k.map T) (k.map u) (k.map v) := by
  have edge := image_entry_iff_l k.map k.inj k.full (KP.exists_pair (ZF.modelsKP Z)) ZN.1
  constructor
  · intro i ni j nj
    obtain ⟨s,sn,rfl⟩ := (k.full _ _).mp ni
    obtain ⟨t,tn,rfl⟩ := (k.full _ _).mp nj
    exact (and_congr (edge _ _ _).symm (edge _ _ _).symm).trans
      ((h.1 s sn t tn).trans (and_congr (edge _ _ _) (edge _ _ _)))
  · intro i ni j nj l nl r nr ia ij la lr
    obtain ⟨s,sn,rfl⟩ := (k.full _ _).mp ni
    obtain ⟨t,tn,rfl⟩ := (k.full _ _).mp nj
    obtain ⟨c,cn,rfl⟩ := (k.full _ _).mp nl
    obtain ⟨d,dn,rfl⟩ := (k.full _ _).mp nr
    exact (edge _ _ _).symm.trans ((h.2 s sn t tn c cn d dn ((edge _ _ _).mpr ia)
      ((edge _ _ _).mpr ij) ((edge _ _ _).mpr la) ((edge _ _ _).mpr lr)).trans (edge _ _ _))

theorem issue30_clash_image {a b d n t s u v : M.Domain}
    (h : Issue30Clash (M:=M) a b d n t s u v) :
    Issue30Clash (M:=N) (k.map a) (k.map b) (k.map d) (k.map n)
      (k.map t) (k.map s) (k.map u) (k.map v) := by
  obtain ⟨an,bn,dn,wu,wv,_,_,_,_,_,_,_,_,_,_,_,_,_,pt,ps,wx,wr,wq,aa,bb,az,by',di,dj,ne,al⟩ := h
  have width := @issue30_width_image M Z N ZN k
  have edge := image_entry_iff_l k.map k.inj k.full (KP.exists_pair (ZF.modelsKP Z)) ZN.1
  exact ⟨k.mem.mpr an,k.mem.mpr bn,k.mem.mpr dn,width wu,width wv,
    _,_,_,_,_,_,_,_,_,_,_,_,_,issue30_pack_image k pt,issue30_pack_image k ps,
    width wx,width wr,width wq,k.mem.mpr aa,k.mem.mpr bb,(edge _ _ _).mp az,
    (edge _ _ _).mp by',(edge _ _ _).mp di,(edge _ _ _).mp dj,fun eq => ne (k.inj eq),
    issue30_align_image Z ZN k al⟩

theorem issue30_bad_step_image {a b d x y : M.Domain}
    (h : Issue30BadStep (M:=M) a b d x y) :
    Issue30BadStep (M:=N) (k.map a) (k.map b) (k.map d) (k.map x) (k.map y) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,p,q,nm,uu,vv,tt,ss,cl⟩ := h
  exact ⟨_,_,_,_,_,_,_,_,_,_,issue30_pack_image k p,issue30_pack_image k q,k.mem.mpr nm,
    (image_subset_iff_l k.map k.inj k.full).mpr uu,(image_subset_iff_l k.map k.inj k.full).mpr vv,
    issue30_extends_image Z ZN k tt,issue30_extends_image Z ZN k ss,issue30_clash_image Z ZN k cl⟩

theorem issue30_blocked_pull {w S L a b d : M.Domain}
    (block : Issue30Blocked (M:=N) (k.map w) (k.map S) (k.map L) (k.map a) (k.map b) (k.map d)) :
    Issue30Blocked (M:=M) w S L a b d := by
  obtain ⟨Y,E,upper,edge,wf⟩ := block
  obtain ⟨X,pool⟩ := issue30_pool Z w S L
  obtainₛ R, _rel, read := ⟪y, x ∈ X | Issue30BadStep(a,b,d,x,y)⟫ using I
  refine ⟨X,R,pool,fun x hx y hy step => (read y x).mpr ⟨hy,hx,step⟩,?_⟩
  intro Q sub ne
  have inc : ∀ x, M.mem x Q → N.mem (k.map x) Y := by
    intro x xq
    obtain ⟨n,hn,t,ht,s,hs,u,hu,v,hv,pack⟩ := (pool x).mp (sub x xq)
    exact (upper _).mpr ⟨_,k.mem.mpr hn,_,k.mem.mpr ht,_,k.mem.mpr hs,_,k.mem.mpr hu,
      _,k.mem.mpr hv,issue30_pack_image k pack⟩
  have image : N.MemberSubset (k.map Q) Y := by
    intro y yq
    obtain ⟨x,xq,rfl⟩ := (k.full _ _).mp yq
    exact inc x xq
  obtain ⟨c,cq⟩ := ne
  obtain ⟨x,xq,minimal⟩ := wf (k.map Q) image ⟨k.map c,k.mem.mpr cq⟩
  obtain ⟨i,iq,rfl⟩ := (k.full _ _).mp xq
  refine ⟨i,iq,?_⟩
  intro j jq ji
  exact minimal (k.map j) (k.mem.mpr jq) (edge _ (inc i iq) _ (inc j jq)
    (issue30_bad_step_image Z ZN k ((read j i).mp ji).2.2))

theorem issue30_fence_pull {w S L : M.Domain}
    (safe : Issue30Fence (M:=N) (k.map w) (k.map S) (k.map L)) :
    Issue30Fence (M:=M) w S L :=
  fun _ aw _ bw _ dw => issue30_blocked_pull Z ZN k
    (safe _ (k.mem.mpr aw) _ (k.mem.mpr bw) _ (k.mem.mpr dw))

#print axioms issue30_bad_step_image
#print axioms issue30_fence_pull
end UltimateL.Intro.WeakCollapse
