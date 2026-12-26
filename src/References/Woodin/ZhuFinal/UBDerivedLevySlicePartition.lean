import UBDerivedLevySliceStage
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 6500000
include Z in
theorem zhu_levy_slice_top {w lam K D P R:M.Domain}
    (hw:M.IsOmega w) (s:ZhuLevySlice Z w lam K D P R):
    ∃b,M.mem b P∧∀p,M.mem p P→Entry_d M p b R:=by
  obtain ⟨o,empty⟩:=KP.exists_empty (ZF.modelsKP Z)
  exact ⟨o,(s.empty Z hw empty).1,fun p hp=>(s.order p o).mpr ⟨hp,(s.empty Z hw empty).1,fun x hx=>(empty x hx).elim⟩⟩

include Z in
theorem zhu_levy_slice_partition {w lam K D D0 D1 P R Q T A U : M.Domain}
    (hw : M.IsOmega w) (whole : ZhuLevySlice Z w lam K D P R)
    (left : ZhuLevySlice Z w lam K D0 Q T) (right : ZhuLevySlice Z w lam K D1 A U)
    (part : ∀ξ,M.mem ξ D↔M.mem ξ D0∨M.mem ξ D1)
    (disj : ∀ξ,M.mem ξ D0→¬M.mem ξ D1)
    {G : M.Domain→Prop} (g : Generic_d M P R P G) :
    let h := fun p=>M.mem p Q∧G p
    ∃ hg : Generic_d M Q T Q h,
    ∃ j:FullMap M (extension_l M Z Q T Q h),
      (∀a,Gval_d M Q T Q h a (j.map a)) ∧
      ∃ Jg : (extension_l M Z Q T Q h).Domain→Prop,
      Generic_d (extension_l M Z Q T Q h) (j.map A) (j.map U) (j.map A) Jg ∧
      (∀p,M.mem p A→(Jg (j.map p)↔G p))∧
      Miso_over_d (extension_l M Z P R P G)
        (extension_l (extension_l M Z Q T Q h) (preserves_zf_l (left.poset Z) Z hg)
          (j.map A) (j.map U) (j.map A) Jg)
        (Gval_d M P R P G) (fun a=>Gval_d (extension_l M Z Q T Q h) (j.map A) (j.map U) (j.map A) Jg (j.map a)) := by
  obtain ⟨C,S,F,prod,OC,dmap,reads⟩ := zhu_levy_slice_product Z hw whole left right part disj
  let J := Pull_generic_d M F G
  obtain ⟨p0,pG0⟩ := g.inhabited
  have hit := (dmap.regular_l (whole.poset Z)).dense_hit_l Z (whole.poset Z) g pG0
    (fun q hq=>dmap.dense q hq.1 hq.2.1)
  have jg : Generic_d M C S C J := reg_generic_l OC (whole.poset Z) Z (dmap.regular_l (whole.poset Z)) g hit
  obtain ⟨b,bq,top⟩ := zhu_levy_slice_top Z hw left
  obtain ⟨H,hg,bH,j,ck,jground,Jg,kg,rows,hproj,iso⟩:=zhu_product_reverse Z prod (left.poset Z) (right.poset Z) OC bq top jg
  obtain ⟨o,empty⟩:=KP.exists_empty (ZF.modelsKP Z)
  have oQ : M.mem o Q := (left.empty Z hw empty).1
  have oA := (right.empty Z hw empty).1
  have subQ q (hq:M.mem q Q):M.mem q P:=by
    obtain ⟨fn,lv⟩ := (left.conditions q).mp hq
    exact (whole.conditions q).mpr ⟨fn,fun x y xy=>by obtain ⟨ξ,ξa,n,nw,px,yξ⟩:=lv x y xy;exact ⟨ξ,(part ξ).mpr (.inl ξa),n,nw,px,yξ⟩⟩
  have subA a (ha:M.mem a A):M.mem a P:=by
    obtain ⟨fn,lv⟩ := (right.conditions a).mp ha
    exact (whole.conditions a).mpr ⟨fn,fun x y xy=>by obtain ⟨ξ,ξD,n,nw,px,yξ⟩:=lv x y xy;exact ⟨ξ,(part ξ).mpr (.inr ξD),n,nw,px,yξ⟩⟩
  have hread p : H p↔M.mem p Q∧G p := by
    constructor
    · intro h
      have pq := (hg.proper p h).1
      obtain ⟨c,s,cJ,cp⟩ := (hproj p).mp h
      obtain ⟨v,cv,vG⟩ := cJ
      obtain ⟨_,q,a,cqa,vr⟩ := (reads c v).mp cv
      obtain ⟨e1,e2⟩:=kpair_injective_l M cqa cp
      subst q a
      exact ⟨pq,g.upward v p vG (subQ p pq)
        ((whole.order v p).mpr ⟨(g.proper v vG).1,subQ p pq,fun x h=>(vr x).mpr (.inl h)⟩)⟩
    · rintro ⟨pq,pG⟩
      obtain ⟨c,cp⟩ := I.total p o
      have cC := (prod.pair c).mpr ⟨p,pq,o,oA,cp⟩
      have cv := (reads c p).mpr ⟨cC,p,o,cp,fun x=>⟨Or.inl,fun h=>h.elim id (fun h=>(empty _ h).elim)⟩⟩
      exact (hproj p).mpr ⟨c,o,⟨p,cv,pG⟩,cp⟩
  have tread a (ha:M.mem a A) : Jg (j.map a)↔G a := by
    constructor
    · intro ag
      obtain ⟨p,pg⟩ := hg.inhabited
      obtain ⟨c,cp⟩ := I.total p a
      have cj := (rows c).mpr ⟨(prod.pair c).mpr ⟨p,(hg.proper p pg).1,a,ha,cp⟩,p,a,cp,pg,ag⟩
      obtain ⟨v,cv,vg⟩ := cj
      obtain ⟨_,p',a',cp',vr⟩ := (reads c v).mp cv
      obtain ⟨e1,e2⟩ := kpair_injective_l M cp' cp
      subst p' a'
      exact g.upward v a vg (subA a ha) ((whole.order v a).mpr
        ⟨(g.proper v vg).1,subA a ha,fun x h=>(vr x).mpr (.inr h)⟩)
    · intro ag
      obtain ⟨c,cp⟩:=I.total o a
      have cv := (reads c a).mpr ⟨(prod.pair c).mpr ⟨o,oQ,a,ha,cp⟩,o,a,cp,
        fun x=>⟨Or.inr,fun h=>h.elim (fun h=>(empty _ h).elim) id⟩⟩
      obtain ⟨_,p,s,cp',_,ks⟩ := (rows c).mp ⟨a,cv,ag⟩
      exact (congrArg j.map (kpair_injective_l M cp' cp).2) ▸ ks
  let h := fun p=>M.mem p Q∧G p
  have eq : H=h := funext fun p=>propext (hread p)
  have iso0 := dmap.ground_l Z OC (whole.poset Z) g
  have fulliso := iso0.symm_l.trans_l iso
  subst H
  exact ⟨hg,j,jground,Jg,kg,tread,fulliso⟩

#print axioms zhu_levy_slice_partition
end UltimateL.RouteCol
