import UBDerivedLevySliceReplace
import YesMetaZFC.Model.Forcing.Stage.Embedding
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 6500000
include Z in
theorem zhu_levy_slice_compatible {w lam K D P R p q : M.Domain}
    (hw : M.IsOmega w) (s : ZhuLevySlice Z w lam K D P R)
    (hp : M.mem p P) (hq : M.mem q P) (agree : Agree_d I p q) :
    Cmp_d M P R P p q := by
  obtain ⟨fp,pv⟩ := (s.conditions p).mp hp
  obtain ⟨fq,qv⟩ := (s.conditions q).mp hq
  obtain ⟨b,bf,bp,bq⟩ := ZF.fn_union_l I Z hw fp fq agree
  obtain ⟨a,ar⟩ := KP.exists_unionOfTwo (ZF.modelsKP Z) p q
  have sub : M.MemberSubset a b := fun x hx=>((ar x).mp hx).elim (bp x) (bq x)
  have aP := (s.conditions a).mpr ⟨⟨pfn_subset_l I bf.1 sub,ZF.finite_subset_l I Z bf.2 sub⟩,fun x y ⟨v,kp,va⟩=>
    ((ar v).mp va).elim (fun h=>pv x y ⟨v,kp,h⟩) (fun h=>qv x y ⟨v,kp,h⟩)⟩
  exact ⟨a,⟨aP,fun eq=>KP.mem_irrefl_d (ZF.modelsKP Z) P (eq ▸ aP),(s.order a p).mpr
    ⟨aP,hp,fun x h=>(ar x).mpr (.inl h)⟩⟩,(s.order a q).mpr ⟨aP,hq,fun x h=>(ar x).mpr (.inr h)⟩⟩

include Z in
/-- The canonical identity regular embedding of an arbitrary coordinate
subslice, with actual restrictions and compatibility. -/
theorem zhu_levy_slice_embedding {w lam K D0 D1 P0 R0 P1 R1 : M.Domain}
    (hw : M.IsOmega w) (subD : M.MemberSubset D0 D1)
    (low : ZhuLevySlice Z w lam K D0 P0 R0) (high : ZhuLevySlice Z w lam K D1 P1 R1) :
    ∃ F,Reg_embed_d M P0 R0 P0 P1 R1 P1 F∧
      ∀p q,Entry_d M p q F↔M.mem p P0∧p=q := by
  have sub p (hp:M.mem p P0):M.mem p P1:=by
    obtain ⟨fn,lv⟩ := (low.conditions p).mp hp
    exact (high.conditions p).mpr ⟨fn,fun x y h=>by obtain ⟨ξ,d,n,nw,pp,yξ⟩:=lv x y h;exact ⟨ξ,subD _ d,n,nw,pp,yξ⟩⟩
  letₛ (point) F := ⟪p ∈ P0 ↦ q ∈ P0 | (∀x,x∈p↔x∈q)⟫ using I with fn,read
  case value => intro p hp; exact ⟨p,hp,fun _=>Iff.rfl,fun q h=>Z.1.eq_of_same_members _ _ h⟩
  have edge p q : Entry_d M p q F↔M.mem p P0∧p=q := (read p q).trans (and_congr_right fun _=>⟨fun h=>Z.1.eq_of_same_members _ _ h,fun h=>h ▸ fun _=>Iff.rfl⟩)
  have nz {p P : M.Domain} (h:M.mem p P):p≠P:=fun eq=>KP.mem_irrefl_d (ZF.modelsKP Z) P (eq ▸ h)
  refine ⟨F,⟨fn.1.1,?_,?_,?_,?_,?_,?_,?_⟩,edge⟩
  · intro p hp _
    exact ⟨p,(edge p p).mpr ⟨hp,rfl⟩⟩
  · intro p q pq
    obtain ⟨hp,rfl⟩:=(edge p q).mp pq
    exact ⟨hp,nz hp,sub _ hp,nz (sub _ hp)⟩
  · exact fun p x y px py=>((edge p x).mp px).2.symm.trans ((edge p y).mp py).2
  · exact fun p q x px qx=>((edge p x).mp px).2.trans ((edge q x).mp qx).2.symm
  · intro p q x y px qy
    obtain ⟨hp,rfl⟩:=(edge p x).mp px
    obtain ⟨hq,rfl⟩:=(edge q y).mp qy
    exact ⟨fun h=>(low.order p q).mpr ⟨hp,hq,((high.order p q).mp h).2.2⟩,
      fun h=>(high.order p q).mpr ⟨sub _ hp,sub _ hq,((low.order p q).mp h).2.2⟩⟩
  · intro p q x y px qy
    obtain ⟨hp,rfl⟩:=(edge p x).mp px
    obtain ⟨hq,rfl⟩:=(edge q y).mp qy
    constructor
    · rintro ⟨s,⟨hs,_,sp⟩,sq⟩
      apply zhu_levy_slice_compatible Z hw low hp hq
      rintro a b c ⟨v,vp,vp'⟩ ⟨u,uq,uq'⟩
      exact ((high.conditions s).mp hs).1.1.1.2 a b c
        ⟨v,vp,((high.order s p).mp sp).2.2 v vp'⟩
        ⟨u,uq,((high.order s q).mp sq).2.2 u uq'⟩
    · rintro ⟨s,⟨hs,_,sp⟩,sq⟩
      exact ⟨s,⟨sub _ hs,nz (sub _ hs),(high.order s p).mpr ⟨sub _ hs,sub _ hp,((low.order s p).mp sp).2.2⟩⟩,
        (high.order s q).mpr ⟨sub _ hs,sub _ hq,((low.order s q).mp sq).2.2⟩⟩
  · intro p hp _
    obtain ⟨K0,pos0⟩:=ZF.exists_cartesianProduct Z I D0 w
    obtain ⟨r,rr,rf,rv⟩:=zhu_levy_slice_cut Z high hp pos0
    have rp : M.mem r P0 := (low.conditions r).mpr ⟨rf,rv⟩
    refine ⟨r,rp,nz rp,?_⟩
    intro q y qy qr
    obtain ⟨hq,rfl⟩:=(edge q y).mp qy
    apply zhu_levy_slice_compatible Z hw high hp (sub _ hq)
    intro x a b xa xb
    obtain ⟨ξ,ξd,n,nw,px,yξ⟩:=((low.conditions q).mp hq).2 x b xb
    have xK: M.mem x K0 := (pos0 x).mpr ⟨ξ,ξd,n,nw,px⟩
    obtain ⟨v,vp,vr⟩ := (rr.2 x a).mpr ⟨xK,xa⟩
    exact ((low.conditions q).mp hq).1.1.1.2 x a b
      ⟨v,vp,((low.order q r).mp qr).2.2 v vr⟩ xb

include Z in
theorem zhu_levy_slice_stage {w lam K D0 D1 P0 R0 P1 R1 : M.Domain}
    (hw : M.IsOmega w) (sub : M.MemberSubset D0 D1)
    (low : ZhuLevySlice Z w lam K D0 P0 R0) (high : ZhuLevySlice Z w lam K D1 P1 R1)
    {G:M.Domain→Prop} (g : Generic_d M P1 R1 P1 G) :
    let H := fun p=>M.mem p P0∧G p
    ∃ _hg : Generic_d M P0 R0 P0 H,
      ∃ e:FullMap (extension_l M Z P0 R0 P0 H) (extension_l M Z P1 R1 P1 G),
      (∀τ y,Qval_d M P0 R0 P0 H τ y→Qval_d M P1 R1 P1 G τ (e.map y)) ∧
      ∀ a y,Gval_d M P0 R0 P0 H a y→Gval_d M P1 R1 P1 G a (e.map y) := by
  let H := fun p=>M.mem p P0∧G p
  obtain ⟨F,emb,edge⟩ := zhu_levy_slice_embedding Z hw sub low high
  have same : Pull_generic_d M F G=H := funext fun p=>propext
    ⟨fun ⟨q,pq,gq⟩=>let h:=(edge p q).mp pq;⟨h.1,h.2.symm ▸ gq⟩,
      fun ⟨hp,gp⟩=>⟨p,(edge p p).mpr ⟨hp,rfl⟩,gp⟩⟩
  have hg : Generic_d M P0 R0 P0 H := same ▸ reg_generic_l (low.poset Z) (high.poset Z) Z emb g (emb.pull_inhabited_l (low.poset Z) Z g)
  have lift := stage_extension_l (low.poset Z) (high.poset Z) Z emb g (same.symm ▸ hg.inhabited)
  rw [same] at lift
  obtain ⟨e,value,full,inj⟩ := lift
  have idF (p q : M.Domain) : Entry_d M p q F↔M.mem p P0∧q=p := (edge p q).trans (and_congr_right fun _=>eq_comm)
  have keep τ y (hy:Qval_d M P0 R0 P0 H τ y):Qval_d M P1 R1 P1 G τ (e y):=
    value y τ τ hy (nmap_identity_l Z idF (qval_name_l hy))
  exact ⟨hg,⟨e,inj,full⟩,keep,fun a y ⟨b,t,bh,ck,ty⟩=>⟨b,t,bh.2,ck,keep t y ty⟩⟩

#print axioms zhu_levy_slice_embedding
#print axioms zhu_levy_slice_stage
end UltimateL.RouteCol
