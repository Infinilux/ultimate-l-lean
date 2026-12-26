import ColumnZhuFixedMapPush

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary Descriptive
open YesMetaZFC.Model.Forcing.Internal
variable {N : Structure.{0}} (NC : N.Models ZFC)
local_alias "Z" => ZFC.models_zf_l NC
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "ext" => YesMetaZFC.Model.Forcing.Internal.extension_l
set_option maxHeartbeats 6900000

/-- With the actual first coordinate map already chosen by the bad
generic, push the actual full old generic along exactly that map.
The full factor and all nonempty prefixes commute by original name
values, and the target's first generic is the specified one. -/
theorem zhu_fixed_first_coherent
    {ω η o n W P R Q T J U b C₁ S₁ A B a Γ : N.Domain}
    (hw : N.IsOmega ω) (empty : ∀x,¬N.mem x o)
    (hn : N.mem n ω) (succ : N.SuccessorOf n o)
    (heights : N.IsSetFunctionFromTo I η ω W)
    (O : Cond_order_d N Q T Q) (hb : N.mem b Q) (top : ∀ q,N.mem q Q→Entry_d N q b T)
    (product : Fp_product_d Z ω η P R) (joint : Prod_d Z Q T P R J U) (OJ : Cond_order_d N J U J)
    (first : Fp_prefix_d Z ω η n C₁ S₁) (small : Prod_d Z Q T C₁ S₁ A B) (OA : Cond_order_d N A B A)
    {G F₁ : N.Domain→Prop} (g : Generic_d N P R P G) (g₁ : Generic_d N A B A F₁)
    (ha : F₁ a) (map : Dmap_at_d C₁ S₁ C₁ A B A Γ a)
    (firstEq : (fun p=>N.mem p C₁∧G p)=Pull_generic_d N Γ F₁) :
    ∃ F : N.Domain→Prop,Generic_d N J U J F ∧
      (fun p=>N.mem p A∧F p)=F₁ ∧
      ∃ f : (ext N Z P R P G).Domain→(ext N Z J U J F).Domain,
        (∀ a b,a∈b↔f a∈f b)∧Function.Injective f∧Function.Surjective f∧
        (∀ a x,Gval_d N P R P G a x↔Gval_d N J U J F a (f x))∧
        ∀ m C S t,N.mem m ω→m≠o→Fp_stage_d Z ω η m C S t→
          ∃ D V,Prod_d Z Q T C S D V∧Cond_order_d N D V D∧
            let H := fun p=>N.mem p C∧G p
            let K := fun p=>N.mem p D∧F p
            let X := ext N Z C S C H
            let Y := ext N Z D V D K
            Generic_d N C S C H∧Generic_d N D V D K∧
            ∃ e : X.Domain→Y.Domain,(∀ a b,a∈b↔e a∈e b)∧Function.Injective e∧Function.Surjective e∧
              (∀ a x,Gval_d N C S C H a x↔Gval_d N D V D K a (e x))∧
              ∀ x y,(∃ τ,Qval_d N C S C H τ x∧Qval_d N P R P G τ y)↔
                ∃ σ,Qval_d N D V D K σ (e x)∧Qval_d N J U J F σ (f y) := by
  let OP := product.order_l Z
  let O₁ := first.order_l Z
  obtain ⟨q₀,hq₀,s₀,hs₀,pair₀⟩ := (small.pair a).mp (g₁.proper a ha).1
  have fs₀ := (first.conditions s₀).mp hs₀
  have hsP : N.mem s₀ P := (product.conditions s₀).mpr ⟨n,hn,fs₀⟩
  have cut₀ : N.IsRestrictionOf I s₀ s₀ n :=
    ⟨fs₀.function.1,fun i s=>⟨fun h=>⟨(fs₀.domain i).mpr ⟨s,h⟩,h⟩,And.right⟩⟩
  have noTail : ∀ p,N.mem p P→Fr_tail_d n p s₀ := fun _ _ i s hi hs=>(hi ((fs₀.domain i).mpr ⟨s,hs⟩)).elim
  obtain ⟨L,Lmap,Ledges⟩ := fp_first_replace_l Z hw empty hn succ first (Or.inl product) OP OJ small joint
    map (g₁.proper a ha).1 pair₀ pair₀ hsP cut₀ noTail
  let F := Push_generic_d J U L G
  have aJ := (joint.pair a).mpr ⟨q₀,hq₀,s₀,hsP,pair₀⟩
  obtain ⟨gen,aF,f,fval,fmem,fi,fo,fg⟩ := zhu_local_push_values Z Lmap OP OJ aJ g
  -- The exact first map is the restriction of the full replacement
  -- map on one-coordinate conditions.
  have firstMap p v : Entry_d N p v Γ↔N.mem p C₁∧Entry_d N p v L := by
    have sameCut {p x : N.Domain} (hp : N.mem p C₁) (hx : N.mem x C₁)
        (h : N.IsRestrictionOf I x p n) : x=p :=
      entry_ext_l N Z.1 h.1 ((first.conditions p).mp hp).function.1
        (fun i s=>(h.2 i s).trans ⟨And.right,fun is=>⟨(((first.conditions p).mp hp).domain i).mpr ⟨s,is⟩,is⟩⟩)
    have sameJoin {p s r : N.Domain} (hp : N.mem p C₁) (hs : N.mem s C₁)
        (h : Ft_join_d n s p r) : r=s :=
      entry_ext_l N Z.1 h.1 ((first.conditions s).mp hs).function.1
        (fun i v=>(h.2 i v).trans ⟨fun h=>h.elim id (fun z=>(z.1
          (((first.conditions p).mp hp).domain i |>.mpr ⟨v,z.2⟩)).elim),Or.inl⟩)
    constructor
    · intro pv
      have hp := (map.domain p v pv).1
      obtain ⟨q,hq,s,hs,vs⟩ := (small.pair v).mp (map.domain p v pv).2.2.1
      have fp := (first.conditions p).mp hp
      have join : Ft_join_d n s p s := ⟨((first.conditions s).mp hs).function.1,
        fun i u=>⟨Or.inl,fun h=>h.elim id (fun z=>(z.1 (fp.domain i |>.mpr ⟨u,z.2⟩)).elim)⟩⟩
      exact ⟨hp,(Ledges p v).mpr ⟨(product.conditions p).mpr ⟨n,hn,fp⟩,.inr ⟨p,v,q,s,s,hp,
        ⟨fp.function.1,fun i u=>⟨fun h=>⟨(fp.domain i).mpr ⟨u,h⟩,h⟩,And.right⟩⟩,vs,pv,vs,join⟩⟩⟩
    · rintro ⟨hp,pv⟩
      rcases ((Ledges p v).mp pv).2 with ⟨eq,_⟩|⟨x,y,q,s,r,hx,cut,ys,xy,vr,j⟩
      · obtain ⟨u,⟨z,pair,zp⟩⟩ := (((first.conditions p).mp hp).domain o).mp succ.predecessor_mem
        exact (empty z (eq ▸ zp)).elim
      · have xeq := sameCut hp hx cut
        have hs := (small.components_l Z (map.domain x y xy).2.2.1 ys).2
        have req := sameJoin hp hs j
        have veq := kpair_unique_l N Z.1 vr (req.symm ▸ ys)
        exact xeq ▸ veq.symm ▸ xy
  have smallSub p (pA : N.mem p A) : N.mem p J := by
    obtain ⟨q,hq,s,hs,ps⟩ := (small.pair p).mp pA
    exact (joint.pair p).mpr ⟨q,hq,s,(product.conditions s).mpr ⟨n,hn,(first.conditions s).mp hs⟩,ps⟩
  obtain ⟨k,_,_,_,_⟩ := joint.prefix_extension_l Z small first product hw hn heights O OJ OA hb top gen
  let K₁ := fun p=>N.mem p A∧F p
  have aK : K₁ a := ⟨(g₁.proper a ha).1,aF⟩
  have pullEq : Pull_generic_d N Γ K₁ = (fun p=>N.mem p C₁∧G p) := by
    funext p
    apply propext
    constructor
    · rintro ⟨v,pv,vA,vF⟩
      have h := (firstMap p v).mp pv
      have hg := zhu_dmap_local_pull_push Z Lmap OP OJ g
      exact ⟨h.1,congrFun hg p |>.mp ⟨v,h.2,vF⟩⟩
    · rintro ⟨pc,pg⟩
      have hg := zhu_dmap_local_pull_push Z Lmap OP OJ g
      obtain ⟨v,pv,vF⟩ := (congrFun hg p).mpr pg
      have x := (firstMap p v).mpr ⟨pc,pv⟩
      exact ⟨v,x,(map.domain p v x).2.2.1,vF⟩
  have firstTarget : K₁=F₁ := by
    have kEq := map.push_pull_l Z OA k aK
    have gEq := map.push_pull_l Z OA g₁ ha
    rw [pullEq,firstEq] at kEq
    exact kEq.symm.trans gEq
  refine ⟨F,gen,firstTarget,f,fmem,fi,fo,fg,?_⟩
  intro m C S t hm pos stage
  let OS := stage.stage.order_l Z
  obtain ⟨D,V,short,OD⟩ := product_order_l Z O OS
  obtain ⟨k,i,ii,_,iv⟩ := joint.prefix_extension_l Z short stage.stage product hw hm heights O OJ OD hb top gen
  have sub : N.MemberSubset n m := by
    rcases (hw.isOrdinal (ZF.modelsKP Z)).wellOrder.linear.compare n hn m hm with eq|lt|gt
    · exact fun i hi=>(eq i).mp hi
    · exact (hw.members_areOrdinals (ZF.modelsKP Z) m hm).transitive n lt
    · rcases (succ m).mp gt with h|h
      · exact (empty m h).elim
      · exact (pos (Z.1.eq_of_same_members m o h)).elim
  have ft := (stage.stage.conditions t).mp stage.member
  obtain ⟨r,fr,cr,_,read⟩ := ft.splice_l Z fs₀ sub
  have rt : Ft_join_d n s₀ t r := ⟨fr.function.1,read⟩
  have hrC := (stage.stage.conditions r).mpr fr
  have hrP := (product.conditions r).mpr ⟨m,hm,fr⟩
  have tailTop p (hp : N.mem p C) : Fr_tail_d n p r := by
    intro i s hi is
    exact ((stage.stage.order p t).mp (stage.top p hp)).2.2 i s ((fr_join_tail_l Z fs₀.domain rt i s hi).mpr is)
  obtain ⟨d,dr⟩ := I.total q₀ r
  have hd := (short.pair d).mpr ⟨q₀,hq₀,r,hrC,dr⟩
  have hdJ := (joint.pair d).mpr ⟨q₀,hq₀,r,hrP,dr⟩
  have dF : F d := by
    obtain ⟨v,hv,hvF⟩ := k.inhabited
    obtain ⟨q,hq,s,hs,vs⟩ := (short.pair v).mp hv
    obtain ⟨w,hF,wa,wv⟩ := gen.directed a v aF hvF
    have hwJ := (gen.proper w hF).1
    obtain ⟨j,hj,u,hu,wu⟩ := (joint.pair w).mp hwJ
    obtain ⟨jq₀,us₀⟩ := (joint.pair_order_l Z hwJ (gen.proper a aF).1 wu pair₀).mp wa
    obtain ⟨_,us⟩ := (joint.pair_order_l Z hwJ (gen.proper v hvF).1 wu vs).mp wv
    obtain ⟨l,_,fu⟩ := (product.conditions u).mp hu
    have le₀ := ((product.order u s₀).mp us₀).2.2
    obtain ⟨x,cx,fx⟩ := fu.restrict_l Z (le₀.domain_l I fu fs₀)
    have frt : Fr_tail_d n u r := by
      intro i y hi iy
      obtain ⟨t,it,yt⟩ := tailTop s hs i y hi iy
      obtain ⟨t',it',tt'⟩ := ((product.order u s).mp us).2.2 i t it
      exact ⟨t',it',fun a ay=>tt' a (yt a ay)⟩
    have ur := (fr_order_l Z cx cr).mpr ⟨((fr_order_l Z cx cut₀).mp le₀).1,frt⟩
    exact gen.upward w d hF hdJ ((joint.pair_order_l Z hwJ hdJ wu dr).mpr
      ⟨jq₀,(product.order u r).mpr ⟨hu,hrP,ur⟩⟩)
  have dk : N.mem d D∧F d := ⟨hd,dF⟩
  obtain ⟨L',L'map,L'edges⟩ := fp_first_replace_l Z hw empty hn succ first
    (Or.inr ⟨m,hm,stage.stage⟩) OS OD small short map (g₁.proper a ha).1 pair₀ dr hrC cr tailTop
  have restrict p v : Entry_d N p v L'↔N.mem p C∧Entry_d N p v L := by
    have subC (hp : N.mem p C) := (product.conditions p).mpr ⟨m,hm,(stage.stage.conditions p).mp hp⟩
    have pne (hp : N.mem p C) : p≠o := by
      intro e
      obtain ⟨s,⟨a,pair,ha⟩⟩ := ((stage.stage.conditions p).mp hp).domain o |>.mp (sub o succ.predecessor_mem)
      exact empty a (e ▸ ha)
    constructor
    · intro h
      obtain ⟨hp,hr⟩ := (L'edges p v).mp h
      exact ⟨hp,(Ledges p v).mpr ⟨subC hp,hr.elim (fun h=>(pne hp h.1).elim) Or.inr⟩⟩
    · rintro ⟨hp,hv⟩
      exact (L'edges p v).mpr ⟨hp,((Ledges p v).mp hv).2.elim (fun h=>(pne hp h.1).elim) Or.inr⟩
  let H := fun p=>N.mem p C∧G p
  let K := fun p=>N.mem p D∧F p
  have eqFull := zhu_dmap_local_pull_push Z Lmap OP OJ g
  have same : Pull_generic_d N L' K=H := funext fun p=>propext
    ⟨fun ⟨v,pv,_,vf⟩=>⟨((restrict p v).mp pv).1, (congrFun eqFull p).mp ⟨v,((restrict p v).mp pv).2,vf⟩⟩,
      fun ⟨hp,hg⟩=>by
        obtain ⟨v,pv,vf⟩ := (congrFun eqFull p).mpr hg
        have pv' := (restrict p v).mpr ⟨hp,pv⟩
        exact ⟨v,pv',(L'map.domain p v pv').2.2.1,vf⟩⟩
  have eg := L'map.toReg_map_d.dense_ground_values_l Z OS OD L'map.functional k dk L'map.dense
  rw [same] at eg
  obtain ⟨e,ev,em,ei,eo,ec⟩ := eg
  obtain ⟨h,l,li,_,lv,_⟩ := stage.stage.extension_l Z product hw hm heights g
  have commute x : i (e x)=f (l x) := by
    obtain ⟨τ,nt,vτ⟩ := value_name_l x
    obtain ⟨σ,ns⟩ := nmap_exists_l N Z L τ
    have n' := (nmap_restriction_l Z restrict nt).mp ns
    exact qval_unique_l (iv (e x) σ (ev x τ σ vτ n')) (fval (l x) τ σ (lv x τ vτ) ns)
  refine ⟨D,V,short,OD,h,k,e,em,ei,eo,ec,fun x y=>?_⟩
  have qvalEmb {B₁ R₁ B₂ R₂ : N.Domain} {H₁ H₂ : N.Domain→Prop}
      (emb : (ext N Z B₁ R₁ B₁ H₁).Domain→(ext N Z B₂ R₂ B₂ H₂).Domain)
      (hemb : ∀ x τ,Qval_d N B₁ R₁ B₁ H₁ τ x→Qval_d N B₂ R₂ B₂ H₂ τ (emb x))
      (x : (ext N Z B₁ R₁ B₁ H₁).Domain) (y : (ext N Z B₂ R₂ B₂ H₂).Domain) :
      (∃ τ,Qval_d N B₁ R₁ B₁ H₁ τ x∧Qval_d N B₂ R₂ B₂ H₂ τ y)↔emb x=y := by
    refine ⟨fun ⟨τ,vτ,vy⟩=>qval_unique_l (hemb x τ vτ) vy,fun eq=>?_⟩
    obtain ⟨τ,_,vτ⟩ := value_name_l x
    exact ⟨τ,vτ,eq ▸ hemb x τ vτ⟩
  refine (qvalEmb l lv x y).trans ?_
  rw [← fi.eq_iff,←commute x]
  exact (qvalEmb i iv (e x) (f y)).symm

#print axioms zhu_fixed_first_coherent
end UltimateL.RouteCol
