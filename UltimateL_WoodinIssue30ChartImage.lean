import UltimateL_WoodinIssue30FrameImage
/-!
# Issue 30: finite typing, prefix closure and old charts survive full maps

Nothing here says a new chart has a good order. These are upward
facts about the old packets and old projection witnesses only.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.RankMarker
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

variable {N : Structure.{0}} (ZN : N.Models ZF) (k : FullMap M N)
local_alias "J" => kp_pair_l (ZF.modelsKP ZN)

theorem issue30_typed_image {w S : M.Domain} (typed : Issue30Typed Z w S) :
    Issue30Typed ZN (k.map w) (k.map S) := by
  intro t ts n nw x r A R F pack width
  obtain ⟨u,us,rfl⟩ := (k.full _ _).mp ts
  obtain ⟨m,mw,rfl⟩ := (k.full _ _).mp nw
  obtain ⟨x₀,r₀,A₀,R₀,F₀,p,rfl,rfl,rfl,rfl,rfl⟩ := issue30_pack_pull Z ZN k pack
  obtain ⟨fx,fr,dr,ord,plate⟩ := typed u us m mw _ _ _ _ _ p
    (issue30_width_pull Z ZN k width)
  obtain ⟨f,d⟩ := issue30_graph_image Z ZN k fr dr
  refine ⟨image_function_l k.map k.inj k.full fx,f,d,?_,issue30_plate_image Z ZN k plate⟩
  intro i α ia
  obtain ⟨j,β,jb,rfl,rfl⟩ := image_entry_pull_l (ZF.modelsKP Z) ZN.1 k.map k.inj k.full ia
  exact image_ordinal_l k.map k.inj k.full Z.1
    (fun _ ne => KP.mem_minimal_exists_d (ZF.modelsKP ZN) ne) (ord j β jb)

include Z ZN in
theorem issue30_level_image {n t : M.Domain} (row : Issue30Level (M:=M) n t) :
    Issue30Level (M:=N) (k.map n) (k.map t) := by
  obtain ⟨x,r,A,R,F,p,w⟩ := row
  refine ⟨_,_,_,_,_,issue30_pack_image k p,?_⟩
  intro i
  constructor
  · intro ni
    obtain ⟨j,nj,rfl⟩ := (k.full n _).mp ni
    obtain ⟨b,jb⟩ := (w j).mp nj
    exact ⟨k.map b,(image_entry_iff_l k.map k.inj k.full
      (KP.exists_pair (ZF.modelsKP Z)) ZN.1 _ _ _).mp jb⟩
  · rintro ⟨b,ib⟩
    obtain ⟨j,c,jc,rfl,rfl⟩ := image_entry_pull_l (ZF.modelsKP Z) ZN.1 k.map k.inj k.full ib
    exact k.mem.mpr ((w j).mpr ⟨c,jc⟩)

include Z ZN in
theorem issue30_extends_image {n t s : M.Domain} (row : Issue30Extends (M:=M) n t s) :
    Issue30Extends (M:=N) (k.map n) (k.map t) (k.map s) := by
  obtain ⟨x,r,A,R,F,y,q,B,T,D,p,p',xy,rq,ab,rt,fd⟩ := row
  have edge := image_entry_iff_l k.map k.inj k.full (KP.exists_pair (ZF.modelsKP Z)) ZN.1
  have pull := @image_entry_pull_l M N (ZF.modelsKP Z) ZN.1 k.map k.inj k.full
  have sub := @image_subset_iff_l M N k.map k.inj k.full
  refine ⟨_,_,_,_,_,_,_,_,_,_,issue30_pack_image k p,issue30_pack_image k p',
    (@sub _ _).mpr xy,(@sub _ _).mpr rq,?_,?_,?_⟩
  · intro i ni
    obtain ⟨j,nj,rfl⟩ := (k.full n _).mp ni
    exact k.mem.trans ((ab j nj).trans k.mem.symm)
  · intro i ni l nl
    obtain ⟨j,nj,rfl⟩ := (k.full n _).mp ni
    obtain ⟨m,nm,rfl⟩ := (k.full n _).mp nl
    exact (edge _ _ _).symm.trans ((rt j nj m nm).trans (edge _ _ _))
  · intro i ni z v iz iv
    obtain ⟨j,nj,rfl⟩ := (k.full n _).mp ni
    obtain ⟨_,a,ja,eq,rfl⟩ := pull iz
    obtain ⟨_,b,jb,eq',rfl⟩ := pull iv
    obtain rfl := k.inj eq
    obtain rfl := k.inj eq'
    exact (@sub _ _).mpr (fd _ nj a b ja jb)

include Z ZN in
theorem issue30_closed_image {w S : M.Domain} (closed : Issue30Closed (M:=M) w S) :
    Issue30Closed (M:=N) (k.map w) (k.map S) := by
  intro m mw s ss ms n nm
  obtain ⟨i,iw,rfl⟩ := (k.full _ _).mp mw
  obtain ⟨u,us,rfl⟩ := (k.full _ _).mp ss
  obtain ⟨j,ji,rfl⟩ := (k.full _ _).mp nm
  obtain ⟨t,ts,jt,step⟩ := closed i iw u us (issue30_level_pull Z ZN k ms) j ji
  exact ⟨k.map t,k.mem.mpr ts,issue30_level_image Z ZN k jt,issue30_extends_image Z ZN k step⟩

theorem issue30_node_image {w h A R F r n t : M.Domain}
    (frame : Issue30Frame Z w A R F) (fh : Structure.IsSetFunction I h)
    (fr : Structure.IsSetFunction I r) (row : Issue30Node Z h A R F r n t) :
    Issue30Node ZN (k.map h) (k.map A) (k.map R) (k.map F) (k.map r) (k.map n) (k.map t) := by
  obtain ⟨c,d,e,x,p,J₀,W,V,k₁,k₂,k₃,k₄,cx,cp,ja,rel,wr,fv,dv,label⟩ := row
  have edge := image_entry_iff_l k.map k.inj k.full (KP.exists_pair (ZF.modelsKP Z)) ZN.1
  have pull := @image_entry_pull_l M N (ZF.modelsKP Z) ZN.1 k.map k.inj k.full
  obtain ⟨fn,dom⟩ := issue30_graph_image Z ZN k fv dv
  refine ⟨k.map c,k.map d,k.map e,k.map x,k.map p,k.map J₀,k.map W,k.map V,
    image_kpair_l k.map k.full k₁,image_kpair_l k.map k.full k₂,
    image_kpair_l k.map k.full k₃,image_kpair_l k.map k.full k₄,
    image_restriction_l Z ZN k.map k.inj k.full fh.1 cx,
    image_restriction_l Z ZN k.map k.inj k.full fr.1 cp,?_,
    issue30_relation_image Z ZN k rel,?_,fn,dom,?_⟩
  · intro i
    constructor
    · intro ij
      obtain ⟨l,lj,rfl⟩ := (k.full _ _).mp ij
      exact ⟨k.mem.mpr ((ja l).mp lj).1,k.mem.mpr ((ja l).mp lj).2⟩
    · rintro ⟨ni,ia⟩
      obtain ⟨l,nl,rfl⟩ := (k.full _ _).mp ni
      exact k.mem.mpr ((ja l).mpr ⟨nl,k.mem.mp ia⟩)
  · intro i j
    constructor
    · intro ij
      obtain ⟨l,m,lm,rfl,rfl⟩ := pull ij
      obtain ⟨lj,mj,lmr⟩ := (wr _ _).mp lm
      exact ⟨k.mem.mpr lj,k.mem.mpr mj,(edge _ _ _).mp lmr⟩
    · rintro ⟨ii,jj,ij⟩
      obtain ⟨l,m,lm,rfl,rfl⟩ := pull ij
      exact (edge _ _ _).mp ((wr _ _).mpr ⟨k.mem.mp ii,k.mem.mp jj,lm⟩)
  · intro i v iv
    obtain ⟨l,u,lu,rfl,rfl⟩ := pull iv
    obtain ⟨z,lz,uz⟩ := label _ _ lu
    exact ⟨k.map z,(edge _ _ _).mp lz,image_restriction_l Z ZN k.map k.inj k.full
      (frame.2.2.2.2.2.2.2.2 _ _ lz).1.1 uz⟩

theorem issue30_chart_image {w S h A R F : M.Domain} (fh : Structure.IsSetFunction I h)
    (chart : Issue30Chart Z S w h A R F) :
    Issue30Chart ZN (k.map S) (k.map w) (k.map h) (k.map A) (k.map R) (k.map F) := by
  obtain ⟨frame,r,fr,dr,ord,cut⟩ := chart
  obtain ⟨fn,dom⟩ := issue30_graph_image Z ZN k fr dr
  refine ⟨issue30_frame_image Z ZN k frame,k.map r,fn,dom,?_,?_⟩
  · intro i α ia
    obtain ⟨j,β,jb,rfl,rfl⟩ := image_entry_pull_l (ZF.modelsKP Z) ZN.1 k.map k.inj k.full ia
    exact image_ordinal_l k.map k.inj k.full Z.1
      (fun _ ne => KP.mem_minimal_exists_d (ZF.modelsKP ZN) ne) (ord j β jb)
  · intro n nw
    obtain ⟨m,mw,rfl⟩ := (k.full _ _).mp nw
    obtain ⟨t,ts,mt⟩ := cut m mw
    exact ⟨k.map t,k.mem.mpr ts,issue30_node_image Z ZN k frame fh fr mt⟩

#print axioms issue30_typed_image
#print axioms issue30_closed_image
#print axioms issue30_chart_image
end UltimateL.Intro.WeakCollapse
